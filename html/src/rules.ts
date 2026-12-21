// Games described by rules: players, a state, and moves that say who may do what when, how it changes the state and
// the payoffs, and who moves next. compileRules plays out every possible play and writes the game tree in the compact
// format (see README.md), with the honest moves marked and descriptions as comments.

import { Poly, Rational } from './poly.ts';

export class RulesError extends Error {
    readonly line: number;
    constructor(line: number, message: string) {
        super(`line ${line}: ${message}`);
        this.line = line;
    }
}

export interface Compiled {
    text: string;
    // the line of the rules for each line of `text` (both counted from 1; index 0 is unused)
    lines: number[];
    leaves: number;
}

const MAX_DEPTH = 100, MAX_LEAVES = 100000, MAX_NUMBER = 2n ** 64n;
// the most terms an amount in the state can have (a product of sums can grow fast)
const MAX_TERMS = 1000;

// ---- expressions ---------------------------------------------------------------

type Expr =
    | { k: 'num', v: Rational }
    | { k: 'id', name: string }
    | { k: 'neg' | 'not', e: Expr }
    | { k: 'bin', op: string, l: Expr, r: Expr }
    | { k: 'index', name: string, args: Expr[] }  // state indexed by players or numbers: NAME[index]...
    | { k: 'call', f: 'prev' | 'next' | 'size', e: Expr }  // the player before or after one, in the order of players:;
                                                          // the number of players in a set
    | { k: 'set', members: string[] };  // a set of players, the value of a parameter over subsets of players

// words that cannot be names
const OPERATORS = ['and', 'or', 'not', 'if', 'then', 'else', 'try', 'catch', 'when', 'for', 'in'];
const KEYWORDS = new Set(['yes', 'no', 'true', 'false', 'me', 'other', ...OPERATORS]);
// and names that cannot be given to the state or to parameters
const RESERVED = new Set([...KEYWORDS, 'prev', 'next', 'size', 'players', 'end']);

function parseExpr(text: string, line: number): Expr {
    const tokens: string[] = [];
    const re = /\s*(?:(\d+(?:\.\d+)?)|([A-Za-z_]\w*)|(<=|>=|!=|[-+*/()=<>\[\]]))/y;
    let pos = 0;
    while (pos < text.length) {
        if (!text.slice(pos).trim()) break;
        re.lastIndex = pos;
        const m = re.exec(text);
        if (!m) throw new RulesError(line, `unexpected "${text.slice(pos).trim()[0]}" in "${text.trim()}"`);
        tokens.push(m[1] || m[2] || m[3]);
        pos = re.lastIndex;
    }
    let i = 0;
    const peek = () => tokens[i];
    const fail = (what: string): never => {
        throw new RulesError(line, `expected ${what} in "${text.trim()}"` + (i < tokens.length ? `, got "${tokens[i]}"` : ''));
    };
    const binary = (next: () => Expr, ops: string[]) => (): Expr => {
        let l = next();
        while (ops.includes(peek())) {
            const op = tokens[i++];
            l = { k: 'bin', op, l, r: next() };
        }
        return l;
    };
    const primary = (): Expr => {
        const t = tokens[i++];
        if (t === undefined) return fail('a value');
        if (t === '(') {
            const e = or();
            if (tokens[i++] !== ')') fail('")"');
            return e;
        }
        if (t === '-') return { k: 'neg', e: primary() };
        if (/^\d/.test(t)) return { k: 'num', v: Rational.parse(t) };
        if (/^[A-Za-z_]/.test(t) && !OPERATORS.includes(t)) {
            if ((t === 'prev' || t === 'next' || t === 'size') && peek() === '(') {
                i++;
                const e = or();
                if (tokens[i++] !== ')') fail('")"');
                return { k: 'call', f: t, e };
            }
            if (peek() !== '[') return { k: 'id', name: t };
            const args: Expr[] = [];
            while (peek() === '[') {
                i++;
                args.push(or());
                if (tokens[i++] !== ']') fail('"]"');
            }
            return { k: 'index', name: t, args };
        }
        i--;
        return fail('a value');
    };
    const product = binary(primary, ['*', '/']);
    const sum = binary(product, ['+', '-']);
    const comparison = binary(sum, ['=', '!=', '<', '<=', '>', '>=', 'in']);
    const negation = (): Expr => {
        if (peek() === 'not') { i++; return { k: 'not', e: negation() }; }
        return comparison();
    };
    const and = binary(negation, ['and']);
    const or = binary(and, ['or']);
    const e = or();
    if (i < tokens.length) fail('the end');
    return e;
}

// the names in e, but not in indexed state (see indexed)
function names(e: Expr | null, out: string[] = []): string[] {
    if (!e) return out;
    if (e.k === 'id') out.push(e.name);
    else if (e.k === 'neg' || e.k === 'not' || e.k === 'call') names(e.e, out);
    else if (e.k === 'bin') { names(e.l, out); names(e.r, out); }
    return out;
}

// the indexed state in e, in its indices too
function indexed(e: Expr | null, out: { name: string, args: Expr[] }[] = []): { name: string, args: Expr[] }[] {
    if (!e) return out;
    if (e.k === 'index') { out.push(e); for (const a of e.args) indexed(a, out); }
    else if (e.k === 'neg' || e.k === 'not' || e.k === 'call') indexed(e.e, out);
    else if (e.k === 'bin') { indexed(e.l, out); indexed(e.r, out); }
    return out;
}

// e with names replaced (by the values of a for, or the parameters of a move); e itself if nothing changes, so that
// the copies of a move share what does not depend on its parameters (see possibleAt)
function subst(e: Expr, env: Map<string, Expr>): Expr {
    switch (e.k) {
        case 'num': case 'set': return e;
        case 'id': return env.get(e.name) ?? e;
        case 'neg': case 'not': case 'call': {
            const x = subst(e.e, env);
            return x === e.e ? e : { ...e, e: x };
        }
        case 'bin': {
            const l = subst(e.l, env), r = subst(e.r, env);
            return l === e.l && r === e.r ? e : { ...e, l, r };
        }
        case 'index': {
            const args = e.args.map(a => subst(a, env));
            return args.every((a, i) => a === e.args[i]) ? e : { ...e, args };
        }
    }
}

// ---- parsing --------------------------------------------------------------------

interface Clause<T> { value: T; line: number }

// what a set line does: NAME = value, ..., or if CONDITION then NAME = value, ... [else ...], where else is followed by
// assignments or another if
type Update =
    | { k: 'set', name: string, args: Expr[], e: Expr, line: number }
    | { k: 'if', cond: Expr, yes: Update[], no: Update[], line: number }
    | { k: 'for', fors: For, body: Update[], line: number };  // set ... for v in DOMAIN (check() expands it)

// the updates and their conditions, all of them, in nested ifs too
function* allUpdates(us: Update[]): Generator<Update> {
    for (const u of us) {
        yield u;
        if (u.k === 'if') { yield* allUpdates(u.yes); yield* allUpdates(u.no); }
        if (u.k === 'for') yield* allUpdates(u.body);
    }
}

// pay ... for v in DOMAIN gives pays with fors (check() expands them)
type Pay = Clause<{ who: Expr, e: Expr, fors?: For }>;

// what a move does, or a case of it: it changes the state, pays, and says who moves next
interface Tail {
    sets: Update[];
    pays: Pay[];
    // next PLAYER, or next try PLAYER catch PLAYER (catch can be followed by try again): the players who may move next,
    // the first one with a possible move moving
    next?: Clause<Expr[]>;
    orEnd?: boolean;  // next ... or end: the game ends if none of them has a possible move
    end?: number;
}

// a case of a move, when [NAME:] CONDITION: a condition of the condition node after the move
interface Case extends Tail {
    name: string;
    when: Expr | null;  // null for true (reveal without cases)
    line: number;
    description: string;
}

// the values of a parameter of a move, or of a variable after for: the players, the numbers from N to M, or names
type Domain = { k: 'players' } | { k: 'subsets' } | { k: 'range', lo: number, hi: number } | { k: 'list', values: string[] };
// for v, ... in DOMAIN, ...
type For = { vars: string[], domain: Domain }[];

interface Move extends Tail {
    name: string;
    params: { name: string, domain: Domain }[];
    players: string[];
    honest: boolean;
    description: string;
    line: number;
    conditions: Clause<Expr>[];
    reveals: Clause<string>[];
    cases: Case[];
    casesByNext?: boolean;  // the cases come from next PLAYER when CONDITION, ...
}

interface Rules {
    header: { text: string, line: number }[];
    players: string[];
    symbols: Set<string>;  // constants and infinitesimals
    unknown: Set<string>;  // those of them that are unknown until revealed
    start: Clause<string>;
    state: Map<string, Clause<Expr>>;
    // state indexed by players or numbers: NAME[v]... = value for v, ... in DOMAIN, ...; check() adds its entries to
    // state, as NAME[A][0] and so on
    indexedState: { name: string, vars: string[], fors: { vars: string[], domain: Domain }[], e: Expr, line: number }[];
    arity: Map<string, number>;
    values: Set<string>;  // names that are values of parameters
    moves: Move[];
    // payoff: pay lines, and if CONDITION with pay lines below it, added at every leaf from the state at the end
    payoff: { cond: Clause<Expr> | null, pays: Pay[], fors?: For }[];
    payoffLine: number;
}

const PASS_THROUGH = ['initial', 'weak_immunity', 'weaker_immunity', 'collusion_resilience', 'practicality', 'honest_utility'];

function splitTop(text: string) { return text.split(',').map(s => s.trim()); }

function parseRules(source: string): Rules {
    const rules: Rules = { header: [], players: [], symbols: new Set(), unknown: new Set(), start: { value: '', line: 0 },
                           state: new Map(), indexedState: [], arity: new Map(), values: new Set(), moves: [], payoff: [],
                           payoffLine: 0 };
    let move: Move | null = null;
    // in the payoff: section: the if whose pay lines are indented below it
    let inPayoff = false, payoffIf: { indent: number, rule: Rules['payoff'][number] } | null = null;
    let block: { indent: number, c: Case } | null = null;  // the case whose lines are indented below its when
    source.split('\n').forEach((raw, k) => {
        const line = k + 1;
        const hash = raw.indexOf('#');
        const code = hash < 0 ? raw : raw.slice(0, hash);
        const description = hash < 0 ? '' : raw.slice(hash + 1).trim();
        if (!code.trim()) return;
        if (code.includes('\t')) throw new RulesError(line, 'use spaces, not tabs');
        const body = code.trim();
        if (/^\s/.test(code) && inPayoff) {
            const indent = code.length - code.trimStart().length, [, word, rest = ''] = body.match(/^(\S+)\s*(.*)$/)!;
            if (payoffIf && indent > payoffIf.indent) {
                if (word !== 'pay') throw new RulesError(line, `expected pay below an if in payoff:, got "${word}" (join conditions with and)`);
                payoffIf.rule.pays.push(...parsePays(rest, line));
                return;
            }
            payoffIf = null;
            if (word === 'if') {
                const f = splitFor(rest, line);
                const rule = { cond: { value: parseExpr(f.text, line), line }, pays: [], fors: f.fors };
                rules.payoff.push(rule);
                payoffIf = { indent, rule };
            } else if (word === 'pay') {
                rules.payoff.push({ cond: null, pays: parsePays(rest, line) });
            } else {
                throw new RulesError(line, `expected pay or if in payoff:, got "${word}"`);
            }
            return;
        }
        if (/^\s/.test(code)) {
            if (!move) throw new RulesError(line, 'an indented line must belong to a move');
            const indent = code.length - code.trimStart().length, word = body.split(/\s/)[0];
            if (block && indent > block.indent) {
                if (word === 'when' || word === 'reveal')
                    throw new RulesError(line, 'a case cannot have a condition node of its own: that needs another move first');
                parseClause(move, block.c, body, line);
                return;
            }
            block = null;
            if (word === 'when') {
                if (move.next || move.end || move.casesByNext) throw new RulesError(line, `move ${move.name} already says what comes next`);
                const c: Case = { ...parseWhen(body.slice(4), line), line, description, sets: [], pays: [] };
                move.cases.push(c);
                block = { indent, c };
                return;
            }
            if (move.cases.length && !move.casesByNext)
                throw new RulesError(line, `indent the lines of a case below its when; the lines of move ${move.name} itself go before its first when`);
            parseClause(move, move, body, line);
            return;
        }
        block = null;
        inPayoff = false;
        payoffIf = null;
        const m = body.match(/^(honest\s+)?move\s+([^\s(]+)\s*(?:\((.*)\))?\s+by\s+(.+)$/);
        if (m) {
            if (!/^[A-Za-z_][\w+-]*$/.test(m[2])) throw new RulesError(line, `bad move name "${m[2]}": use letters, digits, _, + and - (not first)`);
            move = { name: m[2], params: m[3] === undefined ? [] : parseParams(m[3], line), players: splitTop(m[4]),
                     honest: !!m[1], description, line, conditions: [], sets: [], pays: [], reveals: [], cases: [] };
            rules.moves.push(move);
            return;
        }
        if (/^(honest\s+)?move\b/.test(body)) throw new RulesError(line, 'expected move NAME by PLAYER, ...');
        move = null;
        const header = body.match(/^([A-Za-z_]+)\s*:\s*(.*)$/);
        if (!header) throw new RulesError(line, `expected a setting (KEY: value) or a move, got "${body}"`);
        const [, key, value] = header;
        if (['players', 'constants', 'infinitesimals', 'unknown_constants', 'unknown_infinitesimals'].includes(key)) {
            for (const n of splitTop(value)) {
                if (!/^[A-Za-z_]\w*$/.test(n)) throw new RulesError(line, `bad name "${n}" in ${key}`);
                if (key === 'players') rules.players.push(n);
                else rules.symbols.add(n);
                if (key.startsWith('unknown_')) rules.unknown.add(n);
            }
            rules.header.push({ text: raw.trimEnd(), line });
        } else if (PASS_THROUGH.includes(key)) {
            rules.header.push({ text: raw.trimEnd(), line });
        } else if (key === 'payoff') {
            if (value.trim()) throw new RulesError(line, 'payoff: has its lines indented below it');
            if (rules.payoffLine) throw new RulesError(line, `payoff: is already on line ${rules.payoffLine}`);
            rules.payoffLine = line;
            inPayoff = true;
        } else if (key === 'start') {
            rules.start = { value: value.trim(), line };
        } else if (key === 'state' && /\bfor\b/.test(value)) {
            // NAME[v]... = value for v, ... in DOMAIN, ...: on a line of its own, as for has commas
            const a = value.match(/^\s*([A-Za-z_]\w*)\s*((?:\[[^\]]*\]\s*)+)=(.*?)\bfor\b(.*)$/);
            if (!a) throw new RulesError(line, `expected state: NAME[v] = value for v in players, got "${value.trim()}"`);
            const vars = [...a[2].matchAll(/\[([^\]]*)\]/g)].map(v => v[1].trim());
            const fors = parseFor(a[4], line);
            const all = fors.flatMap(f => f.vars);
            for (const v of vars)
                if (!all.includes(v)) throw new RulesError(line, `the indices of ${a[1]} must be the names after for, got "${v}"`);
            for (const v of all) {
                if (RESERVED.has(v)) throw new RulesError(line, `${v} cannot be the name after for: that is a keyword`);
                if (vars.filter(w => w === v).length !== 1)
                    throw new RulesError(line, `${v} must be an index of ${a[1]} once, as in ${a[1]}[${v}]`);
            }
            rules.indexedState.push({ name: a[1], vars, fors, e: parseExpr(a[3], line), line });
        } else if (key === 'state') {
            for (const part of splitTop(value)) {
                if (part.includes('[')) throw new RulesError(line, `indexed state needs for: ${part} for p in players`);
                const a = part.match(/^([A-Za-z_]\w*)\s*=\s*(.+)$/);
                if (!a) throw new RulesError(line, `expected NAME = value in state, got "${part}"`);
                if (rules.state.has(a[1])) throw new RulesError(line, `${a[1]} is in the state twice`);
                rules.state.set(a[1], { value: parseExpr(a[2], line), line });
            }
        } else if (key === 'honest') {
            throw new RulesError(line, 'mark the honest moves with "honest move" instead of honest: lines');
        } else {
            throw new RulesError(line, `unknown setting "${key}"`);
        }
    });
    return rules;
}

// a line below a move (tail = move), or below a case of it (tail = the case)
function parseClause(move: Move, tail: Tail, body: string, line: number) {
    const inCase = tail !== move;
    const nesting = () => new RulesError(line, 'a case cannot have a condition node of its own: that needs another move first');
    const [, word, rest = ''] = body.match(/^(\S+)\s*(.*)$/)!;
    const decided = () => {
        if (tail.next || tail.end || (!inCase && move.cases.length))
            throw new RulesError(line, `move ${move.name} already says what comes next`);
    };
    if (word === 'if') {
        if (inCase) throw new RulesError(line, 'a case cannot have if lines: put them on the move, or use set if');
        move.conditions.push({ value: parseExpr(rest, line), line });
    } else if (word === 'set') {
        const f = splitFor(rest, line), us = parseUpdates(f.text, line);
        tail.sets.push(...(f.fors ? [{ k: 'for' as const, fors: f.fors, body: us, line }] : us));
    } else if (word === 'pay') {
        tail.pays.push(...parsePays(rest, line));
    } else if (word === 'next') {
        decided();
        if (/\bwhen\b/.test(rest)) {
            // next PLAYER when CONDITION, ...: a case for each
            if (inCase) throw nesting();
            move.cases = splitTop(rest).map(part => {
                const m = part.match(/^(.*?)\bwhen\b(.*)$/);
                if (!m) throw new RulesError(line, `expected next PLAYER when CONDITION, ..., got "${part}"`);
                const c: Case = { ...parseWhen(m[2], line), line, description: '', sets: [], pays: [] };
                if (m[1].trim() === 'end') c.end = line;
                else Object.assign(c, parseTarget(m[1], line));
                return c;
            });
            move.casesByNext = true;
            return;
        }
        Object.assign(tail, parseTarget(rest, line));
    } else if (word === 'end') {
        decided();
        if (rest) throw new RulesError(line, 'end takes nothing after it');
        tail.end = line;
    } else if (word === 'reveal') {
        if (inCase) throw nesting();
        for (const n of splitTop(rest)) {
            if (!/^[A-Za-z_]\w*$/.test(n)) throw new RulesError(line, `expected reveal NAME, ..., got "${n}"`);
            move.reveals.push({ value: n, line });
        }
    } else {
        throw new RulesError(line, `expected if, set, pay, next, end, reveal or when, got "${word}"`);
    }
}

// TEXT for v in DOMAIN, ...: the text, and what follows for
function splitFor(text: string, line: number): { text: string, fors?: For } {
    const m = text.match(/^(.*?)\bfor\b(.*)$/);
    return m ? { text: m[1], fors: parseFor(m[2], line) } : { text };
}

function parsePays(text: string, line: number): Pay[] {
    const f = splitFor(text, line);
    if (f.fors) return parsePays(f.text, line).map(p => ({ ...p, value: { ...p.value, fors: f.fors } }));
    return splitTop(text).map(part => {
        const a = part.match(/^([^:]+):(.+)$/);
        if (!a) throw new RulesError(line, `expected pay PLAYER: amount, got "${part}"`);
        return { value: { who: parseExpr(a[1], line), e: parseExpr(a[2], line) }, line };
    });
}

// what follows next: PLAYER, try PLAYER catch ..., each with or end after it
function parseTarget(text: string, line: number): { next: Clause<Expr[]>, orEnd: boolean } {
    // (or is also the boolean operator, so take a trailing "or end" off first)
    const orEnd = text.trim().match(/^(.*?)\s+or\s+end$/);
    return { next: { value: parseNext(orEnd ? orEnd[1] : text, line), line }, orEnd: !!orEnd };
}

// [NAME:] CONDITION, after when
function parseWhen(text: string, line: number): { name: string, when: Expr } {
    const m = text.match(/^\s*([A-Za-z_]\w*)\s*:(.*)$/);
    return m ? { name: m[1], when: parseExpr(m[2], line) } : { name: '', when: parseExpr(text, line) };
}

function parseNext(text: string, line: number): Expr[] {
    text = text.trim();
    if (!/^try\b/.test(text)) return [parseExpr(text, line)];
    const m = text.match(/^try\b(.*?)\bcatch\b(.*)$/);
    if (!m) throw new RulesError(line, `expected next try PLAYER catch PLAYER, got "${text}"`);
    return [parseExpr(m[1], line), ...parseNext(m[2], line)];
}

function parseUpdates(text: string, line: number): Update[] {
    text = text.trim();
    if (/^if\b/.test(text)) {
        const m = text.match(/^if\b(.*?)\bthen\b(.*?)(?:\belse\b(.*))?$/);
        if (!m) throw new RulesError(line, `expected set if CONDITION then NAME = value, ... [else ...], got "${text}"`);
        if (/^\s*if\b/.test(m[2]))
            throw new RulesError(line, 'an if right after then is not allowed: join the conditions with and, or use else if');
        return [{ k: 'if', cond: parseExpr(m[1], line), yes: parseAssignments(m[2], line),
                  no: m[3] === undefined ? [] : parseUpdates(m[3], line), line }];
    }
    return parseAssignments(text, line);
}

function parseAssignments(text: string, line: number): Update[] {
    return splitTop(text).map(part => {
        const bad = () => new RulesError(line, `expected set NAME = value, got "${part}"`);
        const name = part.match(/^[A-Za-z_]\w*/);
        if (!name) throw bad();
        // the indices, each in [...], which can have [...] in them
        const args: Expr[] = [];
        let i = name[0].length;
        while (true) {
            while (part[i] === ' ') i++;
            if (part[i] !== '[') break;
            let depth = 0, j = i;
            do {
                if (part[j] === '[') depth++;
                else if (part[j] === ']') depth--;
                j++;
            } while (depth > 0 && j < part.length);
            if (depth > 0) throw bad();
            args.push(parseExpr(part.slice(i + 1, j - 1), line));
            i = j;
        }
        if (part[i] !== '=' || /^[=<>!]/.test(part.slice(i + 1))) throw bad();
        return { k: 'set', name: name[0], args, e: parseExpr(part.slice(i + 1), line), line };
    });
}

// the values after NAME: in the parameters of a move, or after in in for
function parseDomain(text: string, line: number): Domain {
    text = text.trim();
    if (text === 'players') return { k: 'players' };
    if (/^subsets\s+of\s+players$/.test(text)) return { k: 'subsets' };
    const r = text.match(/^(-?\d+)\s*\.\.\s*(-?\d+)$/);
    if (r) {
        const lo = Number(r[1]), hi = Number(r[2]);
        if (lo > hi) throw new RulesError(line, `${text} has no numbers: the first must not be larger than the last`);
        if (hi - lo >= 1000) throw new RulesError(line, `${text} has more than 1000 numbers`);
        return { k: 'range', lo, hi };
    }
    if (!/^[A-Za-z_]\w*$/.test(text)) throw new RulesError(line, `expected players, N..M, or names, got "${text}"`);
    return { k: 'list', values: [text] };
}

// move NAME(PARAM: DOMAIN, ...): a list of names goes on after the commas
function parseParams(text: string, line: number): Move['params'] {
    const params: Move['params'] = [];
    for (const part of splitTop(text)) {
        const a = part.match(/^([A-Za-z_]\w*)\s*:(.*)$/);
        const last = params[params.length - 1];
        if (a) {
            if (RESERVED.has(a[1])) throw new RulesError(line, `a parameter cannot be called ${a[1]}: that is a keyword`);
            if (params.some(p => p.name === a[1])) throw new RulesError(line, `the parameter ${a[1]} is there twice`);
            params.push({ name: a[1], domain: parseDomain(a[2], line) });
        } else if (last && last.domain.k === 'list' && /^[A-Za-z_]\w*$/.test(part)) {
            last.domain.values.push(part);
        } else {
            throw new RulesError(line, `expected NAME: values in the parameters of the move, got "${part}"`);
        }
    }
    if (!params.length) throw new RulesError(line, 'expected parameters NAME: values between the parentheses');
    return params;
}

// v, ... in DOMAIN, ... after for (the players or N..M)
function parseFor(text: string, line: number): For {
    const fors = [];
    let rest = text;
    while (true) {
        const a = rest.match(/^\s*((?:[A-Za-z_]\w*\s*,\s*)*[A-Za-z_]\w*)\s+in\s+(players|-?\d+\s*\.\.\s*-?\d+)\s*(?:,(.*))?$/);
        if (!a) throw new RulesError(line, `expected for NAME, ... in players (or N..M), got "for ${text.trim()}"`);
        fors.push({ vars: splitTop(a[1]), domain: parseDomain(a[2], line) });
        if (a[3] === undefined) return fors;
        rest = a[3];
    }
}

// the values of a domain, as expressions
function domainValues(d: Domain, players: string[]): Expr[] {
    if (d.k === 'players') return players.map(name => ({ k: 'id', name }));
    if (d.k === 'list') return d.values.map(name => ({ k: 'id', name }));
    if (d.k === 'subsets') {
        // the empty set, then those of one player, of two, ..., each in the order of players:
        const all: string[][] = [];
        const pick = (from: number, size: number, chosen: string[]) => {
            if (chosen.length === size) { all.push(chosen); return; }
            for (let i = from; i < players.length; i++) pick(i + 1, size, [...chosen, players[i]]);
        };
        for (let size = 0; size <= players.length; size++) pick(0, size, []);
        return all.map(members => ({ k: 'set', members }));
    }
    return Array.from({ length: d.hi - d.lo + 1 }, (_, i) => ({ k: 'num', v: Rational.parse(String(Math.abs(d.lo + i))) }))
        .map((e, i) => d.lo + i < 0 ? { k: 'neg', e } as Expr : e as Expr);
}

// how a value shows in the name of state or a move: A, 0, -1, none, A+B (a set of players; none if empty)
function valueText(e: Expr): string {
    return e.k === 'id' ? e.name : e.k === 'num' ? e.v.n.toString() : e.k === 'neg' ? '-' + valueText(e.e)
        : e.k === 'set' ? new PlayerSet(e.members).toString() : '?';
}

// every combination of values for the names
function bindings(vars: { name: string, values: Expr[] }[]): Map<string, Expr>[] {
    let out = [new Map<string, Expr>()];
    for (const v of vars) out = out.flatMap(b => v.values.map(x => new Map(b).set(v.name, x)));
    return out;
}

function substUpdates(us: Update[], env: Map<string, Expr>): Update[] {
    const s = (e: Expr) => subst(e, env);
    return us.map(u => u.k === 'set' ? { ...u, args: u.args.map(s), e: s(u.e) }
        : u.k === 'if' ? { ...u, cond: s(u.cond), yes: substUpdates(u.yes, env), no: substUpdates(u.no, env) }
        : { ...u, body: substUpdates(u.body, env) });
}

function substPay(p: Pay, env: Map<string, Expr>): Pay {
    return { ...p, value: { ...p.value, who: subst(p.value.who, env), e: subst(p.value.e, env) } };
}

// every combination of values for the names after for
function forBindings(fors: For, players: string[]): Map<string, Expr>[] {
    return bindings(fors.flatMap(f => f.vars.map(name => ({ name, values: domainValues(f.domain, players) }))));
}

// a move with values for its parameters
function instance(m: Move, env: Map<string, Expr>): Move {
    const s = (e: Expr) => subst(e, env);
    const tail = <T extends Tail>(t: T): T => ({
        ...t, sets: substUpdates(t.sets, env), pays: t.pays.map(p => substPay(p, env)),
        next: t.next && { ...t.next, value: t.next.value.map(s) },
    });
    const name = [m.name, ...m.params.map(p => valueText(env.get(p.name)!))].join('_');
    return {
        ...tail(m), name, params: [],
        players: m.players.map(p => { const v = env.get(p); return v ? (v.k === 'id' ? v.name : valueText(v)) : p; }),
        conditions: m.conditions.map(c => ({ ...c, value: s(c.value) })),
        cases: m.cases.map(c => ({ ...tail(c), when: c.when && s(c.when) })),
    };
}

// ---- checks ---------------------------------------------------------------------

function check(rules: Rules) {
    const { players, symbols, state } = rules;
    if (!players.length) throw new RulesError(1, 'the game needs a players: line');
    if (!rules.start.line) rules.start = { value: players[0], line: rules.header[0].line };
    if (!players.includes(rules.start.value)) throw new RulesError(rules.start.line, `${rules.start.value} is not a player`);
    if (!rules.moves.length) throw new RulesError(rules.start.line, 'the game needs moves: move NAME by PLAYER');
    for (const [name, c] of state) {
        if (players.includes(name) || symbols.has(name) || RESERVED.has(name))
            throw new RulesError(c.line, `the state cannot be called ${name}: that is a player, constant or keyword`);
    }
    // indexed state: an entry NAME[A][0] for each combination of indices
    for (const d of rules.indexedState) {
        if (players.includes(d.name) || symbols.has(d.name) || RESERVED.has(d.name) || state.has(d.name) || rules.arity.has(d.name))
            throw new RulesError(d.line, `the state cannot be called ${d.name}: that is a player, constant, keyword or already in the state`);
        rules.arity.set(d.name, d.vars.length);
        const values = new Map(d.fors.flatMap(f => f.vars.map(v => [v, domainValues(f.domain, players)])));
        for (const b of bindings([...values].map(([name, values]) => ({ name, values })))) {
            const key = d.name + d.vars.map(v => `[${valueText(b.get(v)!)}]`).join('');
            state.set(key, { value: subst(d.e, b), line: d.line });
        }
    }
    // set, pay and payoff: lines with for: a copy for each combination of values
    const loop = (fors: For, line: number, params: string[]) => {
        for (const v of fors.flatMap(f => f.vars)) {
            if (RESERVED.has(v) || players.includes(v) || symbols.has(v) || state.has(v) || rules.arity.has(v) || params.includes(v))
                throw new RulesError(line, `${v} cannot be the name after for: that is a keyword, player, constant, parameter or in the state`);
            if (fors.flatMap(f => f.vars).filter(w => w === v).length > 1) throw new RulesError(line, `${v} is after for twice`);
        }
        return forBindings(fors, players);
    };
    const unrollUpdates = (us: Update[], params: string[]): Update[] => us.flatMap(u => u.k === 'for'
        ? loop(u.fors, u.line, params).flatMap(b => substUpdates(unrollUpdates(u.body, params), b))
        : u.k === 'if' ? [{ ...u, yes: unrollUpdates(u.yes, params), no: unrollUpdates(u.no, params) }] : [u]);
    const unrollPays = (ps: Pay[], params: string[]): Pay[] => ps.flatMap(p => p.value.fors
        ? loop(p.value.fors, p.line, params).map(b => substPay({ ...p, value: { ...p.value, fors: undefined } }, b)) : [p]);
    for (const m of rules.moves) {
        const params = m.params.map(p => p.name);
        for (const t of [m, ...m.cases]) {
            t.sets = unrollUpdates(t.sets, params);
            t.pays = unrollPays(t.pays, params);
        }
    }
    rules.payoff = rules.payoff.flatMap(r => {
        const pays = unrollPays(r.pays, []);
        if (!r.fors) return [{ ...r, pays }];
        if (!pays.length) throw new RulesError(r.cond!.line, 'the if needs pay lines indented below it');
        return loop(r.fors, r.cond!.line, []).map(b => ({ cond: r.cond && { ...r.cond, value: subst(r.cond.value, b) },
                                                         pays: pays.map(p => substPay(p, b)) }));
    });
    // moves with parameters: a move for each combination of values, named NAME_value_...
    rules.moves = rules.moves.flatMap(m => {
        if (!m.params.length) return [m];
        for (const p of m.params) {
            if (players.includes(p.name) || symbols.has(p.name) || state.has(p.name) || rules.arity.has(p.name))
                throw new RulesError(m.line, `a parameter cannot be called ${p.name}: that is a player, constant or in the state`);
            if (p.domain.k === 'list') for (const v of p.domain.values) if (!players.includes(v)) rules.values.add(v);
        }
        return bindings(m.params.map(p => ({ name: p.name, values: domainValues(p.domain, players) }))).map(b => instance(m, b));
    });
    // the values that names in the state take (e.g. phase = open), so that a misspelled one is caught
    const values = new Set<string>(rules.values);
    const value = (e: Expr) => { if (e.k === 'id' && !state.has(e.name) && !KEYWORDS.has(e.name) && !symbols.has(e.name)) values.add(e.name); };
    for (const c of state.values()) value(c.value);
    for (const m of rules.moves)
        for (const t of [m, ...m.cases]) for (const u of allUpdates(t.sets)) if (u.k === 'set') value(u.e);
    // `amount`: in a value of the state, which can be an amount over constants
    const known = (name: string, line: number, me: boolean, amount = false) => {
        if ((name === 'me' || name === 'other') && !me) throw new RulesError(line, `${name} only makes sense in a move`);
        if (name === 'other' && players.length !== 2) throw new RulesError(line, 'other only makes sense with two players');
        if (symbols.has(name) && amount) return;
        if (symbols.has(name))
            throw new RulesError(line, `${name} is a constant: it can be paid, used after when, or be part of an amount in the state, but not decide an if or be an index`);
        if (rules.arity.has(name)) throw new RulesError(line, `${name} needs ${rules.arity.get(name) === 1 ? 'an index' : 'indices'}, as in ${name}[me]`);
        if (!state.has(name) && !players.includes(name) && !KEYWORDS.has(name) && !values.has(name))
            throw new RulesError(line, `unknown name ${name}`);
    };
    // indexed state in e: declared, with as many indices as declared, whose names are known
    const indices = (e: Expr | null, line: number, me: boolean) => {
        for (const x of indexed(e)) {
            const n = rules.arity.get(x.name);
            if (n === undefined) throw new RulesError(line, `${x.name} is not indexed state (state: ${x.name}[p] = ... for p in players)`);
            if (n !== x.args.length) throw new RulesError(line, `${x.name} has ${n} ${n === 1 ? 'index' : 'indices'}, not ${x.args.length}`);
            for (const a of x.args) for (const v of names(a)) known(v, line, me);
        }
    };
    // the names in a condition or a value
    const refs = (e: Expr | null, line: number, me: boolean, amount = false) => {
        for (const n of names(e)) known(n, line, me, amount);
        indices(e, line, me);
    };
    // the names in an amount paid, or a side of a condition after when
    const amounts = (e: Expr, line: number, me: boolean, what: string) => {
        for (const n of names(e))
            if (!symbols.has(n) && !state.has(n))
                throw new RulesError(line, rules.arity.has(n) ? `${n} needs an index, as in ${n}[A]`
                    : `${n} ${what} must be a constant, an infinitesimal, or a number or amount in the state`);
        indices(e, line, me);
    };
    // the player paid: a player, me, other, or any expression giving one, such as prev(me) or a name in the state
    const payee = (who: Expr, line: number, me: boolean) => {
        if (who.k === 'id' && (who.name === 'me' || who.name === 'other') && !me)
            throw new RulesError(line, `${who.name} only makes sense in a move: nobody moves at the end of the game`);
        if (who.k === 'id' && !players.includes(who.name) && who.name !== 'me' && who.name !== 'other' && !state.has(who.name))
            throw new RulesError(line, `${who.name} is not a player`);
        refs(who, line, me);
    };
    for (const c of state.values()) refs(c.value, c.line, false, true);
    const checkTail = (t: Tail) => {
        const nexts = t.next ? t.next.value.map(e => ({ value: e, line: t.next!.line })) : [];
        for (const c of nexts) refs(c.value, c.line, true);
        for (const u of allUpdates(t.sets)) {
            if (u.k === 'set') {
                const n = rules.arity.get(u.name);
                if (n === undefined && !state.has(u.name)) throw new RulesError(u.line, `${u.name} is not in the state (add it to a state: line)`);
                if ((n ?? 0) !== u.args.length)
                    throw new RulesError(u.line, n === undefined ? `${u.name} has no indices` : `${u.name} has ${n} ${n === 1 ? 'index' : 'indices'}, not ${u.args.length}`);
                for (const a of u.args) refs(a, u.line, true);
            }
            if (u.k === 'set') refs(u.e, u.line, true, true);
            else if (u.k !== 'for') refs(u.cond, u.line, true);
        }
        for (const p of t.pays) {
            payee(p.value.who, p.line, true);
            amounts(p.value.e, p.line, true, 'in a payoff');
        }
    };
    for (const r of rules.payoff) {
        if (r.cond) {
            if (!r.pays.length) throw new RulesError(r.cond.line, 'the if needs pay lines indented below it');
            refs(r.cond.value, r.cond.line, false);
        }
        for (const p of r.pays) {
            payee(p.value.who, p.line, false);
            amounts(p.value.e, p.line, false, 'in a payoff');
        }
    }
    for (const m of rules.moves) {
        for (const p of m.players)
            if (!players.includes(p)) throw new RulesError(m.line, `${p} is not a player`);
        for (const r of m.reveals)
            if (!rules.unknown.has(r.value)) throw new RulesError(r.line, `${r.value} is not an unknown constant or infinitesimal`);
        if (!m.cases.length && !m.next && !m.end) throw new RulesError(m.line, `move ${m.name} needs "next PLAYER" or "end" below it`);
        // reveal without cases: a condition node with the one condition true
        if (m.reveals.length && !m.cases.length) {
            m.cases = [{ name: '', when: null, line: m.reveals[0].line, description: '', sets: [], pays: [],
                         next: m.next, orEnd: m.orEnd, end: m.end }];
            m.next = m.orEnd = m.end = undefined;
        }
        for (const c of m.conditions) refs(c.value, c.line, true);
        checkTail(m);
        for (const c of m.cases) {
            if (!c.next && !c.end) throw new RulesError(c.line, `the case needs "next PLAYER" or "end" below it`);
            checkTail(c);
            for (const n of names(c.when!))
                if (!symbols.has(n) && !state.has(n) && !['yes', 'no', 'true', 'false'].includes(n))
                    throw new RulesError(c.line, rules.arity.has(n) ? `${n} needs an index, as in ${n}[A]`
                        : `${n} after when must be a constant, an infinitesimal, or a number or amount in the state`);
            indices(c.when, c.line, true);
        }
    }
}

// ---- playing it out ---------------------------------------------------------------

// a set of players, in the order of players:
class PlayerSet {
    readonly members: string[];
    constructor(members: string[]) { this.members = members; }
    toString() { return this.members.length ? this.members.join('+') : 'none'; }
}

// an amount is a Poly with constants or infinitesimals in it (one without them is a number, a Rational)
type Value = boolean | Rational | string | PlayerSet | Poly;

// what evaluating needs besides the state: the constants and infinitesimals, and whether amounts can be divided by them
interface Context {
    symbols: Set<string>;
    divide: boolean;
}

interface Position {
    turn: string;
    state: Map<string, Value>;
    payoffs: Poly[];
    ctx: Context;
}

function show(v: Value) {
    if (v instanceof Rational) return v.decimal() ?? `${v.n}/${v.d}`;
    if (v instanceof Poly) {
        try { return v.toString(); } catch { return 'an amount'; }
    }
    return String(v);
}

// the amount as a Value: a number if it has no constants in it
const amountValue = (p: Poly): Value => p.asConstant() ?? p;

function evaluate(e: Expr, pos: Position, players: string[], line: number, where: string): Value {
    const ev = (e: Expr): Value => evaluate(e, pos, players, line, where);
    const fail = (message: string): never => { throw new RulesError(line, message + where); };
    const number = (v: Value) => v instanceof Rational ? v : fail(v instanceof Poly ? `${show(v)} is an amount, not a number` : `${show(v)} is not a number`);
    const bool = (v: Value) => typeof v === 'boolean' ? v : fail(`${show(v)} is not yes or no`);
    switch (e.k) {
        case 'num': return e.v;
        case 'id':
            if (pos.state.has(e.name)) return pos.state.get(e.name)!;
            if (e.name === 'yes' || e.name === 'true') return true;
            if (e.name === 'no' || e.name === 'false') return false;
            if (e.name === 'me') return pos.turn;
            if (pos.ctx.symbols.has(e.name)) return Poly.symbol(e.name);
            if (e.name === 'other') return players.find(p => p !== pos.turn)!;
            return e.name;
        case 'neg': {
            const v = ev(e.e);
            return v instanceof Poly ? v.neg() : number(v).neg();
        }
        case 'not': return !bool(ev(e.e));
        case 'index': return pos.state.get(key(e.name, e.args, pos, players, line, where))!;
        case 'set': return new PlayerSet(e.members);
        case 'call': {
            if (e.f === 'size') {
                const v = ev(e.e);
                return v instanceof PlayerSet ? Rational.parse(String(v.members.length)) : fail(`size(${show(v)}): ${show(v)} is not a set of players`);
            }
            const p = ev(e.e), i = players.indexOf(p as string);
            if (typeof p !== 'string' || i < 0) fail(`${e.f}(${show(p)}): ${show(p)} is not a player`);
            return players[(i + (e.f === 'next' ? 1 : players.length - 1)) % players.length];
        }
        case 'bin': {
            if (e.op === 'and') return bool(ev(e.l)) && bool(ev(e.r));
            if (e.op === 'or') return bool(ev(e.l)) || bool(ev(e.r));
            const l = ev(e.l), r = ev(e.r);
            if (e.op === 'in') {
                if (!(r instanceof PlayerSet)) fail(`${show(r)} after in is not a set of players`);
                return (r as PlayerSet).members.includes(l as string);
            }
            if (l instanceof Poly || r instanceof Poly) {
                if (!['+', '-', '*', '/'].includes(e.op)) {
                    const side = l instanceof Poly ? e.l : e.r, v = l instanceof Poly ? l : r;
                    const name = side.k === 'id' ? side.name + ' ' : side.k === 'index' ? side.name + '[...] ' : '';
                    fail(`${name}is an amount (${show(v)}): its value is not known while the tree is built, so ${e.op} cannot compare it (compare amounts after when)`);
                }
                const a = l instanceof Poly ? l : Poly.constant(number(l)), b = r instanceof Poly ? r : Poly.constant(number(r));
                let v: Poly;
                if (e.op === '/') {
                    const inv = b.inverse();
                    if (!inv) fail('an amount can only be divided by a number other than 0 or a product of constants, such as 2 * price, not by a sum');
                    if (!pos.ctx.divide && inv!.symbols().size)
                        fail('an amount can only be divided by constants in a game with condition nodes or unknown constants (CheckMate reads / only there)');
                    v = a.mul(inv!);
                } else v = e.op === '+' ? a.add(b) : e.op === '-' ? a.add(b.neg()) : a.mul(b);
                for (const c of v.terms.values())
                    if ((c.n < 0n ? -c.n : c.n) > MAX_NUMBER || c.d > MAX_NUMBER) fail('a number in an amount in the state gets larger than 2^64');
                if (v.terms.size > MAX_TERMS) fail(`an amount in the state gets more than ${MAX_TERMS} terms`);
                return amountValue(v);
            }
            if (e.op === '=' || e.op === '!=') {
                if (typeof l !== typeof r || (l instanceof Rational) !== (r instanceof Rational) || (l instanceof PlayerSet) !== (r instanceof PlayerSet))
                    fail(`cannot compare ${show(l)} with ${show(r)}`);
                const same = l instanceof Rational ? l.n === (r as Rational).n && l.d === (r as Rational).d
                    : l instanceof PlayerSet ? l.toString() === r.toString() : l === r;
                return e.op === '=' ? same : !same;
            }
            const a = number(l), b = number(r);
            // e.g. a number squared in every move would outgrow memory
            const small = (v: Rational) => (v.n < 0n ? -v.n : v.n) > MAX_NUMBER || v.d > MAX_NUMBER
                ? fail(`a number in the state gets larger than 2^64`) : v;
            switch (e.op) {
                case '+': return small(a.add(b));
                case '-': return small(a.add(b.neg()));
                case '*': return small(a.mul(b));
                case '/': return b.isZero() ? fail('division by zero') : small(a.div(b));
            }
            const diff = a.add(b.neg()).n;
            return e.op === '<' ? diff < 0n : e.op === '<=' ? diff <= 0n : e.op === '>' ? diff > 0n : diff >= 0n;
        }
    }
}

// the entry of indexed state NAME[index]... at pos
function key(name: string, args: Expr[], pos: Position, players: string[], line: number, where: string): string {
    const k = name + args.map(a => `[${show(evaluate(a, pos, players, line, where))}]`).join('');
    if (!pos.state.has(k)) throw new RulesError(line, `${k} is not in the state${where}`);
    return k;
}

// `divide`: whether amounts can be divided by constants, which CheckMate reads only in games with condition nodes or
// unknowns
function payoff(e: Expr, pos: Position, symbols: Set<string>, line: number, where: string, players: string[], divide = true): Poly {
    const ev = (e: Expr): Poly => payoff(e, pos, symbols, line, where, players, divide);
    switch (e.k) {
        case 'num': return Poly.constant(e.v);
        case 'id': {
            if (symbols.has(e.name)) return Poly.symbol(e.name);
            const v = pos.state.get(e.name);
            if (v instanceof Poly) return v;
            if (!(v instanceof Rational)) throw new RulesError(line, `${e.name} is ${show(v!)}, not a number or an amount${where}`);
            return Poly.constant(v);
        }
        case 'index': {
            const k = key(e.name, e.args, pos, players, line, where), v = pos.state.get(k)!;
            if (v instanceof Poly) return v;
            if (!(v instanceof Rational)) throw new RulesError(line, `${k} is ${show(v)}, not a number or an amount${where}`);
            return Poly.constant(v);
        }
        case 'call': {
            if (e.f !== 'size') throw new RulesError(line, `${e.f}(...) is a player, not an amount`);
            const v = evaluate(e, pos, players, line, where);
            return Poly.constant(v as Rational);
        }
        case 'set': throw new RulesError(line, 'a set of players is not an amount');
        case 'neg': return ev(e.e).neg();
        case 'not': throw new RulesError(line, 'not in a payoff');
        case 'bin': {
            const l = ev(e.l), r = ev(e.r);
            if (e.op === '+') return l.add(r);
            if (e.op === '-') return l.add(r.neg());
            if (e.op === '*') return l.mul(r);
            if (e.op === '/') {
                const inv = r.inverse();
                if (!inv) throw new RulesError(line, 'a payoff can only be divided by a number other than 0 or a product of constants, such as 2 * price, not by a sum');
                if (!divide && inv.symbols().size)
                    throw new RulesError(line, 'a payoff can only be divided by constants in a game with condition nodes or unknown constants (CheckMate reads / only there)');
                return l.mul(inv);
            }
            throw new RulesError(line, `${e.op} in a payoff`);
        }
    }
}

// a condition after when, as CheckMate reads it: comparisons of sums over constants, infinitesimals and numbers in the
// state, joined by & | and !
function constraint(e: Expr, pos: Position, symbols: Set<string>, line: number, where: string, players: string[]): string {
    const c = (e: Expr): string => constraint(e, pos, symbols, line, where, players);
    // (& and | bind equally tightly in CheckMate)
    const group = (e: Expr) => e.k === 'bin' && (e.op === 'and' || e.op === 'or') ? `(${c(e)})` : c(e);
    if (e.k === 'not') return `!(${c(e.e)})`;
    if (e.k === 'id' && ['yes', 'true', 'no', 'false'].includes(e.name)) return e.name === 'yes' || e.name === 'true' ? 'true' : 'false';
    if (e.k === 'bin' && (e.op === 'and' || e.op === 'or')) return `${group(e.l)} ${e.op === 'and' ? '&' : '|'} ${group(e.r)}`;
    if (e.k === 'bin' && ['=', '!=', '<', '<=', '>', '>='].includes(e.op)) {
        const side = (s: Expr) => {
            try {
                return payoff(s, pos, symbols, line, where, players).toString();
            } catch (err) {
                if (err instanceof RulesError) throw err;
                throw new RulesError(line, (err as Error).message.replace('the payoff', 'the condition') + where);
            }
        };
        return `${side(e.l)} ${e.op} ${side(e.r)}`;
    }
    throw new RulesError(line, 'expected a comparison after when, such as price > cost');
}

export function compileRules(source: string): Compiled {
    const rules = parseRules(source);
    check(rules);
    const { players, symbols } = rules;
    // a game with condition nodes or unknowns, which CheckMate reads as a CEFG
    const conditional = rules.unknown.size > 0 || rules.moves.some(m => m.cases.length > 0 || m.reveals.length > 0);
    const out: string[] = [], lines: number[] = [0];
    const emit = (text: string, line: number) => { out.push(text); lines.push(line); };
    for (const h of rules.header) emit(h.text, h.line);
    emit('', rules.start.line);

    const ctx: Context = { symbols, divide: conditional };
    // an amount in the state can only use unknowns that are revealed by then
    const revealedIn = (v: Value, k: string, line: number, revealed: Set<string>, where: string) => {
        if (v instanceof Poly)
            for (const s of v.symbols())
                if (rules.unknown.has(s) && !revealed.has(s))
                    throw new RulesError(line, `${k} would be an amount with ${s}, which is not revealed yet${where}`);
        return v;
    };
    const initial: Position = { turn: rules.start.value, state: new Map(), payoffs: players.map(() => new Poly()), ctx };
    for (const [name, c] of rules.state)
        initial.state.set(name, revealedIn(evaluate(c.value, initial, players, c.line, ''), name, c.line, new Set(), ' (at the start)'));

    let leaves = 0;
    // the index of the player that p pays
    const paid = (p: Pay, pos: Position, where: string) => {
        const who = evaluate(p.value.who, pos, players, p.line, where);
        if (typeof who !== 'string' || !players.includes(who)) throw new RulesError(p.line, `${show(who)} is not a player${where}`);
        return players.indexOf(who);
    };
    const after = (history: string[]) => history.length ? ` (after ${history.join(' ')})` : ' (at the start)';
    // the moves of the player to move at `pos` that are possible there
    const possibleAt = (pos: Position, where: string) => {
        // (a condition that does not use the parameters of a move is the same in all its copies: decided once)
        const decided = new Map<Expr, boolean>();
        return rules.moves.filter(m => m.players.includes(pos.turn) && m.conditions.every(c => {
            let v: Value | undefined = decided.get(c.value);
            if (v === undefined) {
                v = evaluate(c.value, pos, players, c.line, where);
                if (typeof v !== 'boolean') throw new RulesError(c.line, `the condition is ${show(v)}, not yes or no${where}`);
                decided.set(c.value, v);
            }
            return v;
        }));
    };
    // the lines below the node at `pos`; `line`: the rules line that led there; `honest`: on an honest history;
    // `revealed`: the unknowns revealed on the way
    const play = (pos: Position, history: string[], indent: string, line: number, honest: boolean, revealed: Set<string>,
                  possible = possibleAt(pos, after(history))) => {
        if (history.length >= MAX_DEPTH)
            throw new RulesError(line, `the game does not end within ${MAX_DEPTH} moves: ${history.slice(0, 12).join(' ')} ...`);
        const where = after(history);
        if (!possible.length)
            throw new RulesError(line, `${pos.turn} moves next${where}, but none of their moves is possible`);
        const seen = new Set<string>();
        for (const m of possible) {
            if (seen.has(m.name)) throw new RulesError(m.line, `two moves ${m.name} are possible at once${where}`);
            seen.add(m.name);
        }
        if (honest && !possible.some(m => m.honest))
            throw new RulesError(line, `the honest play reaches ${pos.turn}${where}, but none of their possible moves ` +
                `(${possible.map(m => m.name).join(', ')}) is honest`);
        // changes to the state and payments of a move or a case, all from the state before the move
        // (`revealed`: the unknowns revealed by then, which amounts in the state can use)
        const update = (state: Map<string, Value>, us: Update[], revealed: Set<string>) => {
            for (const u of us) {
                if (u.k === 'set') {
                    const k = u.args.length ? key(u.name, u.args, pos, players, u.line, where) : u.name;
                    state.set(k, revealedIn(evaluate(u.e, pos, players, u.line, where), k, u.line, revealed, where));
                    continue;
                }
                if (u.k === 'for') throw new Error('for is unrolled by check()');
                const c = evaluate(u.cond, pos, players, u.line, where);
                if (typeof c !== 'boolean') throw new RulesError(u.line, `the condition is ${show(c)}, not yes or no${where}`);
                update(state, c ? u.yes : u.no, revealed);
            }
        };
        const pay = (payoffs: Poly[], ps: Pay[]) => {
            for (const p of ps) {
                const i = paid(p, pos, where);
                payoffs[i] = payoffs[i].add(payoff(p.value.e, pos, symbols, p.line, where, players, conditional));
            }
        };
        for (const m of possible) {
            const state = new Map(pos.state), payoffs = pos.payoffs.slice();
            // a condition node after the move reveals the unknowns in its conditions and after reveal (before anything
            // reads the state the move leaves, so its own set lines can use them)
            const shown = [...new Set(m.reveals.map(r => r.value))], now = new Set([...revealed, ...shown]);
            for (const c of m.cases) for (const n of names(c.when)) if (rules.unknown.has(n)) now.add(n);
            update(state, m.sets, now);
            pay(payoffs, m.pays);
            const mark = honest && m.honest ? 'honest ' : '', nextHistory = history.concat([m.name]);
            const comment = (d: string) => d ? '  # ' + d : '';
            // what follows the move or a case of it, on the line that starts with `head` (at `at`) and below it
            const follow = (head: string, at: string, t: Tail, state: Map<string, Value>, payoffs: Poly[], description: string,
                            line: number, revealed: Set<string>) => {
                const leaf = () => {
                    if (++leaves > MAX_LEAVES) throw new RulesError(line, `the game has more than ${MAX_LEAVES} ways to end`);
                    // what payoff: adds, from the state at the end
                    const end: Position = { turn: '', state, payoffs, ctx }, at = after(nextHistory);
                    payoffs = payoffs.slice();
                    for (const r of rules.payoff) {
                        if (r.cond) {
                            const v = evaluate(r.cond.value, end, players, r.cond.line, at);
                            if (typeof v !== 'boolean') throw new RulesError(r.cond.line, `the condition is ${show(v)}, not yes or no${at}`);
                            if (!v) continue;
                        }
                        for (const p of r.pays) {
                            const i = paid(p, end, at);
                            payoffs[i] = payoffs[i].add(payoff(p.value.e, end, symbols, p.line, at, players, conditional));
                        }
                    }
                    players.forEach((p, i) => {
                        for (const s of payoffs[i].symbols())
                            if (rules.unknown.has(s) && !revealed.has(s))
                                throw new RulesError(line, `the payoff of ${p} uses ${s}, which is not revealed yet${after(nextHistory)}`);
                    });
                    let text;
                    try {
                        text = players.map((p, i) => `${p}: ${payoffs[i]}`).join(', ');
                    } catch (err) {
                        throw new RulesError(line, (err as Error).message + after(nextHistory));
                    }
                    emit(`${head} -> ${text}${description}`, line);
                };
                if (t.end) return leaf();
                // the first player after try with a possible move, or else the last one
                let next = '', nextPos: Position | null = null, nextPossible: Move[] = [];
                for (const e of t.next!.value) {
                    const v = evaluate(e, { ...pos, state }, players, t.next!.line, where);
                    if (typeof v !== 'string' || !players.includes(v))
                        throw new RulesError(t.next!.line, `${show(v)} is not a player${where}`);
                    next = v;
                    nextPos = { turn: next, state, payoffs, ctx };
                    nextPossible = possibleAt(nextPos, after(nextHistory));
                    if (nextPossible.length) break;
                }
                if (t.orEnd && !nextPossible.length) return leaf();
                emit(`${head} -> ${next}${description}`, line);
                play(nextPos!, nextHistory, at + '  ', line, honest && m.honest, revealed, nextPossible);
            };
            if (!m.cases.length) {
                follow(`${indent}${mark}${m.name}`, indent, m, state, payoffs, comment(m.description), m.line, revealed);
                continue;
            }
            // a condition node, with a condition for each case
            emit(`${indent}${mark}${m.name} -> ?${shown.length ? ' reveals ' + shown.join(', ') : ''}${comment(m.description)}`, m.line);
            for (const c of m.cases) {
                const caseState = new Map(state), casePayoffs = payoffs.slice();
                update(caseState, c.sets, now);
                pay(casePayoffs, c.pays);
                const condition = c.when ? constraint(c.when, pos, symbols, c.line, where, players) : 'true';
                follow(`${indent}  if ${c.name ? c.name + ': ' : ''}${condition}`, indent + '  ', c, caseState, casePayoffs,
                       comment(c.description), c.line, now);
            }
        }
    };
    emit(rules.start.value, rules.start.line);
    play(initial, [], '  ', rules.start.line, true, new Set());
    return { text: out.join('\n') + '\n', lines, leaves };
}

// does this text look like rules rather than a game tree?
export const looksLikeRules = (text: string) => /^(honest\s+)?move\s/m.test(text);
