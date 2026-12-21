import { test } from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { compileRules, looksLikeRules, RulesError } from '../../html/src/rules.ts';

// the tree part of the compiled game: the lines after the blank line that ends the header
const tree = (source: string) => compileRules(source).text.split('\n\n')[1].trimEnd();

const fails = (source: string, line: number, message: RegExp) => assert.throws(() => compileRules(source), (e: unknown) => {
    assert.ok(e instanceof RulesError, String(e));
    assert.equal(e.line, line, e.message);
    assert.match(e.message, message);
    return true;
});

test('a game without state', () => {
    assert.equal(tree(`players: A, B
honest move go by A
  next B
honest move stop by B
  pay A: 1, B: 2
  end
move quit by A
  end
`), `A
  honest go -> B
    honest stop -> A: 1, B: 2
  quit -> A: 0, B: 0`);
});

test('the header is copied, comments and all, and start defaults to the first player', () => {
    const { text } = compileRules(`# a comment
players: A  # the first
players: B
constants: x, y
infinitesimals: e
initial: x > y
practicality: x > 0
honest move go by A
  end
`);
    assert.equal(text, `players: A  # the first
players: B
constants: x, y
infinitesimals: e
initial: x > y
practicality: x > 0

A
  honest go -> A: 0, B: 0
`);
});

test('the lines of the rules that each line of the tree comes from', () => {
    const source = `players: A, B
start: B

honest move go by B  # line 4
  next A
honest move stop by A
  end
`;
    const { text, lines } = compileRules(source);
    const at = (s: string) => lines[text.split('\n').findIndex(l => l.includes(s)) + 1];
    assert.equal(at('players'), 1);
    assert.equal(at('honest go'), 4);
    assert.equal(at('honest stop'), 6);
    assert.equal(lines[text.split('\n').indexOf('B') + 1], 2);
});

test('honest moves are marked only along the honest plays', () => {
    assert.equal(tree(`players: A, B
honest move fair by A
  next B
move cheat by A
  next B
honest move accept by B
  end
`), `A
  honest fair -> B
    honest accept -> A: 0, B: 0
  cheat -> B
    accept -> A: 0, B: 0`);
});

test('several honest moves give several honest plays', () => {
    const source = `players: A, B
honest move x by A
  end
honest move y by A
  end
`;
    assert.equal(tree(source), `A
  honest x -> A: 0, B: 0
  honest y -> A: 0, B: 0`);
});

test('state, conditions and changes', () => {
    assert.equal(tree(`players: A, B
constants: c
state: n = 0, open = yes, phase = start

honest move step by A, B
  if open and n < 2
  set n = n + 1, phase = middle
  pay me: c
  next other

honest move close by A, B
  if n = 2 and not (phase = start)
  set open = no
  pay A: n * c
  end
`), `A
  honest step -> B
    honest step -> A
      honest close -> A: 3 * c, B: c`);
});

test('set uses the state before the move', () => {
    assert.equal(tree(`players: A, B
state: a = 1, b = 2
honest move swap by A
  set a = b, b = a
  next B
honest move show by B
  if a = 2 and b = 1
  end
`), `A
  honest swap -> B
    honest show -> A: 0, B: 0`);
});

test('next can be any expression that gives a player', () => {
    assert.equal(tree(`players: A, B, C
state: last = C
honest move go by A
  if last = C
  set last = A
  next last
honest move stop by A
  if last = A
  end
`), `A
  honest go -> A
    honest stop -> A: 0, B: 0, C: 0`);
});

test('next ... or end: the game ends where the next player has no possible move', () => {
    assert.equal(tree(`players: A, B
state: n = 0
honest move add by A, B
  if n < 2
  set n = n + 1
  pay me: 1
  next other or end
move stop by B
  if n = 1
  end
`), `A
  honest add -> B
    honest add -> A: 1, B: 1
    stop -> A: 1, B: 0`);
    // without "or end", A has no possible move at the end
    fails(`players: A, B
state: n = 0
honest move add by A, B
  if n < 2
  set n = n + 1
  next other
`, 3, /A moves next \(after add add\), but none of their moves is possible/);
});

test('next ... or end: the next player can be any expression', () => {
    assert.equal(tree(`players: A, B
state: done = no
honest move go by A
  set done = yes
  next (B) or end
honest move stop by B
  if not done
  end
`), `A
  honest go -> A: 0, B: 0`);
});

test('next try ... catch ...: the first of the players with a possible move moves next', () => {
    assert.equal(tree(`players: A, B, C
state: n = 0
honest move go by A, B, C
  if n < 2
  set n = n + 1
  next try B catch C
honest move stop by C
  end
honest move done by B
  if n = 2
  end
`), `A
  honest go -> B
    honest go -> B
      honest done -> A: 0, B: 0, C: 0`);
    // B has no possible move at first, so C moves; then B can, and does
    assert.equal(tree(`players: A, B, C
state: n = 0
honest move go by A
  set n = n + 1
  next try B catch C
honest move stop by C
  next try B catch A
honest move done by B
  if n = 2
  end
`).split('\n')[1], '  honest go -> C');
});

test('next try ... catch try ... catch ... or end', () => {
    assert.equal(tree(`players: A, B, C
state: k = 0
honest move go by A, B, C
  if k < 1
  set k = k + 1
  next try B catch try C catch A or end
`), `A
  honest go -> A: 0, B: 0, C: 0`);
    assert.equal(tree(`players: A, B, C
state: k = 0
honest move go by A
  set k = k + 1
  next try B catch try C catch me or end
honest move stop by C
  end
`), `A
  honest go -> C
    honest stop -> A: 0, B: 0, C: 0`);
    // without or end, the last player without a possible move is an error
    fails(`players: A, B
state: k = 0
honest move go by A
  if k = 0
  set k = 1
  next try B catch A
`, 3, /A moves next \(after go\), but none of their moves is possible/);
});

test('set if ... then ... else, from the player who moves and the state', () => {
    assert.equal(tree(`players: A, B
state: n = 0, leader = A, phase = open
honest move go by A, B
  if n < 3
  set if me = A then leader = me, n = n + 2 else if leader = A then leader = B, n = n + 1 else leader = A, n = n + 1
  set if n >= 2 then phase = closed
  next other or end
honest move stop by A, B
  if phase = closed and leader = B
  end
`), `A
  honest go -> B
    honest go -> A
      honest stop -> A: 0, B: 0`);
});

test('set if ... then ... else computes only the branch it takes', () => {
    assert.equal(tree(`players: A
state: n = 0, m = 1
honest move go by A
  set if n = 0 then m = m else m = m / n
  end
`), `A
  honest go -> A: 0`);
});

test('when: a condition node after the move, with a case for each condition', () => {
    assert.equal(tree(`players: A, B
constants: fee
unknown_constants: price, cost
state: n = 2, phase = open
honest move sell by A  # sells
  pay A: fee
  reveal price
  when up: price > n * cost  # a good market
    pay A: price - cost
    set phase = closed
    next B
  when price <= n * cost
    end
honest move buy by B
  if phase = closed
  end
`), `A
  honest sell -> ? reveals price  # sells
    if up: price > 2 * cost -> B  # a good market
      honest buy -> A: fee + price - cost, B: 0
    if price <= 2 * cost -> A: fee, B: 0`);
});

test('next PLAYER when CONDITION, ...: cases that differ only in what comes next', () => {
    assert.equal(tree(`players: A, B
unknown_constants: x
honest move go by A
  next B when big: x > 1, try B catch A or end when x <= 1 and x > 0, end when x <= 0
honest move stop by B
  pay B: x
  end
`), `A
  honest go -> ?
    if big: x > 1 -> B
      honest stop -> A: 0, B: x
    if x <= 1 & x > 0 -> B
      honest stop -> A: 0, B: x
    if x <= 0 -> A: 0, B: 0`);
});

test('reveal without cases: a condition node with the one condition true', () => {
    assert.equal(tree(`players: A
unknown_constants: x
honest move go by A
  reveal x
  pay A: x
  end
`), `A
  honest go -> ? reveals x
    if true -> A: x`);
});

test('conditions after when are written as CheckMate reads them', () => {
    assert.equal(tree(`players: A
constants: c
unknown_infinitesimals: e
state: n = 0.5
honest move go by A
  when not (c > 1 and e < n) or c = 0 or (c >= 2 and yes)
    end
  when c / 4 != -e and no
    end
`), `A
  honest go -> ?
    if (!(c > 1 & e < 0.5) | c = 0) | (c >= 2 & true) -> A: 0
    if 0.25 * c != -e & false -> A: 0`);
});

test('payoff: adds to the payoffs at every leaf, from the state at the end', () => {
    assert.equal(tree(`players: A, B
constants: m, fee
infinitesimals: eps
state: contract = null, n = 2

payoff:  # at the end
  pay A: -fee
  if contract = unlocked
    pay B: n * m, A: -n * m
  if contract = expired and n > 1
    pay A: -eps

honest move lock by A
  set contract = locked, n = 3
  pay A: fee
  next B
move skip by A
  end
honest move unlock by B
  set contract = unlocked
  end
move wait by B
  set contract = expired
  end
`), `A
  honest lock -> B
    honest unlock -> A: -3 * m, B: 3 * m
    wait -> A: -eps, B: 0
  skip -> A: -fee, B: 0`);
});

test('payoff: counts for the unknowns that must be revealed', () => {
    fails(`players: A
unknown_constants: x
payoff:
  pay A: x
honest move go by A
  end
`, 5, /the payoff of A uses x, which is not revealed yet \(after go\)/);
    assert.equal(tree(`players: A
unknown_constants: x
payoff:
  pay A: x
honest move go by A
  reveal x
  end
`), `A
  honest go -> ? reveals x
    if true -> A: x`);
});

test('indexed state: NAME[v] = value for v in players, read and set with any index', () => {
    assert.equal(tree(`players: A, B, C
constants: m
state: locked[p] = no for p in players
state: knows[p][q] = p = q for p, q in players
payoff:
  if locked[B]
    pay B: m
honest move lock by A, B, C
  if not locked[me] and knows[me][me]
  set locked[me] = yes, knows[next(me)][me] = yes
  next next(me) or end
`), `A
  honest lock -> B
    honest lock -> C
      honest lock -> A: 0, B: m, C: 0`);
    // A knows C's secret only once C has told it: start with C
    assert.equal(tree(`players: A, B, C
constants: m
start: C
state: knows[p][q] = p = q for p, q in players
state: paid[p] = 0 for p in players
payoff:
  if knows[B][A]
    pay B: m
honest move tell by A, B, C
  if not knows[next(me)][me]
  set knows[next(me)][me] = yes, paid[me] = paid[me] + 1
  pay prev(me): paid[next(me)] + 1
  next next(me)
honest move stop by A, B, C
  if knows[next(me)][me]
  end
`), `C
  honest tell -> A
    honest tell -> B
      honest tell -> C
        honest stop -> A: 2, B: 1 + m, C: 1`);
});

test('indexed state: numbers as indices, and indices computed from the state', () => {
    assert.equal(tree(`players: A
state: slot[i] = 0 for i in -1..1
state: at = -1
honest move put by A
  if at <= 1
  set slot[at] = at * 10, at = at + 1
  next A or end
`), `A
  honest put -> A
    honest put -> A
      honest put -> A: 0`);
    assert.equal(tree(`players: A
constants: c
state: v[i][p] = i for i in 1..2, p in players
honest move go by A
  pay A: v[2][A] * c + v[1][me]
  end
`), `A
  honest go -> A: 2 * c + 1`);
});

test('moves with parameters: a move for each combination of values, named after them', () => {
    assert.equal(tree(`players: A, B
constants: m
state: last = none
honest move lock(slot: 0..1, who: players) by A
  set last = who
  pay who: slot * m
  next B
honest move bid(v: low, high) by B
  if last = A or v = high
  pay me: 1
  end
`), `A
  honest lock_0_A -> B
    honest bid_low -> A: 0, B: 1
    honest bid_high -> A: 0, B: 1
  honest lock_0_B -> B
    honest bid_high -> A: 0, B: 1
  honest lock_1_A -> B
    honest bid_low -> A: m, B: 1
    honest bid_high -> A: m, B: 1
  honest lock_1_B -> B
    honest bid_high -> A: 0, B: m + 1`);
    // a parameter can be a player who moves, and be used in the cases of a condition node
    assert.equal(tree(`players: A, B
start: B
state: done = no
honest move go(p: players) by p
  if not done
  set done = yes
  next A
honest move stop by A
  if done
  end
`), `B
  honest go_B -> A
    honest stop -> A: 0, B: 0`);
    assert.equal(tree(`players: A, B
unknown_constants: x
state: done = no
honest move go(p: players, k: 1..2) by A
  if not done
  set done = yes
  next p when x < k, end when x >= k
honest move stop by A, B
  if done
  end
`).split('\n').slice(0, 9).join('\n'), `A
  honest go_A_1 -> ?
    if x < 1 -> A
      honest stop -> A: 0, B: 0
    if x >= 1 -> A: 0, B: 0
  honest go_A_2 -> ?
    if x < 2 -> A
      honest stop -> A: 0, B: 0
    if x >= 2 -> A: 0, B: 0`);
});

test('set, pay and payoff: lines with for: a copy for each value, all from the state before the move', () => {
    // n becomes 5, 2, 2; the move pays m and 1 for each player from n = 1, 1, 1; payoff: pays n, and m to A (from C)
    assert.equal(tree(`players: A, B, C
constants: m
state: n[p] = 1 for p in players
payoff:
  pay p: n[p] for p in players
  if n[p] > 2 for p in players
    pay p: m, prev(p): -m
honest move go by A
  set n[p] = n[p] + n[next(p)] for p in players
  set if p = A then n[p] = 5 for p in players
  pay p: n[p] * m, me: 1 for p in players
  end
`), `A
  honest go -> A: 2 * m + 8, B: m + 2, C: 2`);
    // in a case, with numbers, and with a parameter of the move
    assert.equal(tree(`players: A
unknown_constants: x
state: s[i] = 0 for i in 1..3
honest move go(k: 2..2) by A
  if s[3] = 0
  when x > 0
    set s[i] = i * k for i in 1..3
    pay A: s[i] for i in 1..3
    next A or end
  when x <= 0
    end
honest move stop by A
  if s[3] = 6
  pay A: s[1] + s[2] + s[3]
  end
`), `A
  honest go_2 -> ?
    if x > 0 -> A
      honest stop -> A: 12
    if x <= 0 -> A: 0`);
});

test('set with indices that have indices in them', () => {
    assert.equal(tree(`players: A, B
state: rep[p] = B for p in players
state: knows[p][q] = no for p, q in players
honest move go by A
  set knows[prev(me)][rep[prev(me)]] = yes, rep [ me ] = A
  next B
honest move stop by B
  if knows[B][B] and rep[A] = A
  end
`), `A
  honest go -> B
    honest stop -> A: 0, B: 0`);
    fails('players: A\nstate: n[p] = 0 for p in players\nhonest move go by A\n  set n[A = 1\n  end\n', 4, /expected set NAME = value/);
});

test('parameters over subsets of players, with in and size', () => {
    assert.equal(tree(`players: A, B, C
constants: m
state: told = none
state: knows[p] = no for p in players
honest move tell(to: subsets of players) by A
  if not me in to
  set told = to
  set if p in to then knows[p] = yes for p in players
  pay me: -size(to) * m
  next B
honest move stop by B
  if knows[C] = (C in told) and (B in told or size(told) = 0)
  end
honest move skip by B
  if not B in told and size(told) > 0
  end
`), `A
  honest tell_none -> B
    honest stop -> A: 0, B: 0, C: 0
  honest tell_B -> B
    honest stop -> A: -m, B: 0, C: 0
  honest tell_C -> B
    honest skip -> A: -m, B: 0, C: 0
  honest tell_B+C -> B
    honest stop -> A: -2 * m, B: 0, C: 0`);
    // sets of players compare with =
    assert.equal(tree(`players: A, B
state: last = none
honest move pick(s: subsets of players) by A
  set last = s
  next B
honest move check(t: subsets of players) by B
  if t = last
  end
`), `A
  honest pick_none -> B
    honest check_none -> A: 0, B: 0
  honest pick_A -> B
    honest check_A -> A: 0, B: 0
  honest pick_B -> B
    honest check_B -> A: 0, B: 0
  honest pick_A+B -> B
    honest check_A+B -> A: 0, B: 0`);
    const H = 'players: A, B\n';
    fails(H + 'honest move go(s: subsets of players) by A\n  if A in me\n  end\n', 3, /A after in is not a set of players/);
    fails(H + 'honest move go(s: subsets of players) by A\n  if size(me) = 0\n  end\n', 3, /size\(A\): A is not a set of players/);
    fails(H + 'honest move go(s: subsets of players) by A\n  if s = A\n  end\n', 3, /cannot compare none with A/);
    fails(H + 'honest move go(s: subsets of players) by A\n  pay A: s\n  end\n', 3, /a set of players is not an amount/);
    fails(H + 'honest move go(s: subsets of A) by A\n  end\n', 2, /expected players, N\.\.M, or names/);
});

test('errors in indexed state and moves with parameters', () => {
    const H = 'players: A, B\n';
    fails(H + 'state: c[p] = 0\nhonest move go by A\n  end\n', 2, /indexed state needs for/);
    fails(H + 'state: c[p] = 0 for q in players\nhonest move go by A\n  end\n', 2, /the indices of c must be the names after for/);
    fails(H + 'state: c[p][p] = 0 for p in players\nhonest move go by A\n  end\n', 2, /p must be an index of c once/);
    fails(H + 'state: c[p] = 0 for p in players, x = 1\nhonest move go by A\n  end\n', 2, /expected for NAME, \.\.\. in players/);
    fails(H + 'state: c = 0\nstate: c[p] = 0 for p in players\nhonest move go by A\n  end\n', 3, /the state cannot be called c/);
    fails(H + 'state: c[p] = 0 for p in players\nhonest move go by A\n  if c > 0\n  end\n', 4, /c needs an index, as in c\[me\]/);
    fails(H + 'state: c[p] = 0 for p in players\nhonest move go by A\n  if c[me][me] > 0\n  end\n', 4, /c has 1 index, not 2/);
    fails(H + 'state: c[p] = 0 for p in players\nhonest move go by A\n  if d[me] > 0\n  end\n', 4, /d is not indexed state/);
    fails(H + 'state: c[p] = 0 for p in players\nhonest move go by A\n  set c = 1\n  end\n', 4, /c has 1 index, not 0/);
    fails(H + 'state: c = 0\nhonest move go by A\n  set c[A] = 1\n  end\n', 4, /c has no indices/);
    fails(H + 'state: c[p] = 0 for p in players\nhonest move go by A\n  pay A: c\n  end\n', 4, /c needs an index/);
    fails(H + 'state: c[i] = 0 for i in 0..1\nhonest move go by A\n  set c[2] = 1\n  end\n', 4, /c\[2\] is not in the state \(at the start\)/);
    fails(H + 'state: c[p] = no for p in players\nhonest move go by A\n  pay A: c[A]\n  end\n', 4, /c\[A\] is false, not a number/);
    fails(H + 'state: c[p] = 0 for p in players\nhonest move go by A\n  pay c[A]: 1\n  end\n', 4, /0 is not a player/);
    fails(H + 'state: c = 0\nhonest move go by A\n  pay c: 1\n  end\n', 4, /0 is not a player \(at the start\)/);
    fails(H + 'honest move go by A\n  pay C: 1\n  end\n', 3, /C is not a player/);
    fails(H + 'honest move go by A\n  next prev(1)\n', 3, /prev\(1\): 1 is not a player/);
    fails(H + 'honest move go(k: 2..1) by A\n  end\n', 2, /2\.\.1 has no numbers/);
    fails(H + 'honest move go(me: 0..1) by A\n  end\n', 2, /a parameter cannot be called me/);
    fails(H + 'honest move go(A: 0..1) by A\n  end\n', 2, /a parameter cannot be called A/);
    fails(H + 'honest move go(k: 0..1, k: players) by A\n  end\n', 2, /the parameter k is there twice/);
    fails(H + 'honest move go(k: 0..1, x) by A\n  end\n', 2, /expected NAME: values in the parameters/);
    fails(H + 'honest move go(k: 0..1) by k\n  end\n', 2, /0 is not a player/);
    fails(H + 'state: x = 0\nhonest move go(v: low, high) by A\n  if v = mid\n  end\n', 4, /unknown name mid/);
    fails(H + 'honest move go by A\n  pay me: 1 for me in players\n  end\n', 3, /me cannot be the name after for/);
    fails(H + 'honest move go(k: 0..1) by A\n  pay A: k for k in players\n  end\n', 3, /k cannot be the name after for/);
    fails(H + 'state: n = 0\nhonest move go by A\n  set n = p for p in players, p in 0..1\n  end\n', 4, /p is after for twice/);
    fails(H + 'honest move go by A\n  pay p: 1 for p in nobody\n  end\n', 3, /expected for NAME, \.\.\. in players/);
    fails(H + 'payoff:\n  if p = A for p in players\nhonest move go by A\n  end\n', 3, /the if needs pay lines/);
    fails(H + 'payoff:\n  if p = A for p in players\n    pay q: 1\nhonest move go by A\n  end\n', 4, /q is not a player/);
});

test('descriptions follow the moves', () => {
    assert.equal(tree(`players: A, B
honest move go by A  # goes on
  next B
honest move stop by B  # ends it
  end
`), `A
  honest go -> B  # goes on
    honest stop -> A: 0, B: 0  # ends it`);
});

test('payoffs are simplified', () => {
    assert.equal(tree(`players: A, B
constants: x
infinitesimals: e
honest move go by A
  pay A: x / 2 + e, B: x - x
  next B
honest move stop by B
  pay A: x / 2 - 2 * e, B: -(x - 1) * 2
  end
`), `A
  honest go -> B
    honest stop -> A: x - e, B: -2 * x + 2`);
});

test('errors in the rules', () => {
    fails('players: A\n\thonest move go by A\n', 2, /tabs/);
    fails('players: A\n  if x\n', 2, /must belong to a move/);
    fails('players: A\nhonest move 1go by A\n  end\n', 2, /bad move name/);
    fails('players: A\nhonest move -go by A\n  end\n', 2, /bad move name/);
    fails('players: A\nhonest move go* by A\n  end\n', 2, /bad move name/);
    fails('players: A\nmove go\n', 2, /expected move NAME by PLAYER/);
    fails('players: A\nwhatever: 1\nhonest move go by A\n  end\n', 2, /unknown setting/);
    fails('players: A\nthis is not a setting\n', 2, /expected a setting/);
    fails('players: A\nstate: n = 1, n = 2\nhonest move go by A\n  end\n', 2, /twice/);
    fails('players: A\nstate: A = 1\nhonest move go by A\n  end\n', 2, /cannot be called A/);
    fails('constants: c\nhonest move go by A\n  end\n', 1, /needs a players: line/);
    fails('players: A\nstart: B\nhonest move go by A\n  end\n', 2, /B is not a player/);
    fails('players: A\n', 1, /needs moves/);
    fails('players: A\nhonest move go by B\n  end\n', 2, /B is not a player/);
    fails('players: A\nhonest move go by A\n  set n = 1\n  end\n', 3, /not in the state/);
    fails('players: A\nstate: n = me\nhonest move go by A\n  end\n', 2, /only makes sense in a move/);
    fails('players: A, B, C\nhonest move go by A\n  next other\n', 3, /two players/);
    fails('players: A, B, C\nhonest move go by A\n  pay other: 1\n  end\n', 3, /two players/);
    fails('players: A\nconstants: c\nhonest move go by A\n  if c > 0\n  end\n', 4, /constant/);
    fails('players: A\nhonest move go by A\n  end now\n', 3, /end takes nothing/);
    fails('players: A\nhonest move go by A\n  end\n  next A\n', 4, /already says what comes next/);
    fails('players: A\nhonest move go by A\n  jump\n', 3, /expected if, set, pay, next, end, reveal or when/);
    fails('players: A\nhonest move go by A\n  next or end\n', 3, /expected a value/);
    fails('players: A\nhonest move go by A\n  next A or end now\n', 3, /expected the end/);
    fails('players: A\nstate: n = 0\nhonest move go by A\n  set if n = 0 n = 1\n  end\n', 4, /expected set if CONDITION then/);
    fails('players: A\nhonest move go by A\n  next try A\n', 3, /expected next try PLAYER catch PLAYER/);
    fails('players: A\nhonest move go by A\n  next try A catch\n', 3, /expected a value/);
    fails('players: A\nhonest move go by A\n  next A catch A\n', 3, /expected the end/);
    fails('players: A\nhonest move go by A\n  next try X catch A\n', 3, /unknown name X/);
    fails('players: A\nstate: try = 0\nhonest move go by A\n  end\n', 2, /cannot be called try/);
    fails('players: A\nunknown_constants: x\nstate: n = 0, p = q\nhonest move go by A\n  when x > 0\n    when x > 1\n      end\n', 6, /cannot have a condition node of its own/);
    fails('players: A\nunknown_constants: x\nstate: n = 0, p = q\nhonest move go by A\n  when x > 0\n    reveal x\n    end\n', 6, /cannot have a condition node of its own/);
    fails('players: A\nunknown_constants: x\nstate: n = 0, p = q\nhonest move go by A\n  when x > 0\n    next A when x > 1, end when x <= 1\n', 6, /cannot have a condition node of its own/);
    fails('players: A\nunknown_constants: x\nstate: n = 0, p = q\nhonest move go by A\n  when x > 0\n    if n = 0\n    end\n', 6, /a case cannot have if lines/);
    fails('players: A\nunknown_constants: x\nstate: n = 0, p = q\nhonest move go by A\n  when x > 0\n    pay A: x\n', 5, /the case needs "next PLAYER" or "end"/);
    fails('players: A\nunknown_constants: x\nstate: n = 0, p = q\nhonest move go by A\n  when x > 0\n  end\n', 6, /indent the lines of a case below its when/);
    fails('players: A\nunknown_constants: x\nstate: n = 0, p = q\nhonest move go by A\n  end\n  when x > 0\n    end\n', 6, /already says what comes next/);
    fails('players: A\nunknown_constants: x\nstate: n = 0, p = q\nhonest move go by A\n  next A when x > 0, end when x <= 0\n  when x > 0\n    end\n', 6, /already says what comes next/);
    fails('players: A\nunknown_constants: x\nstate: n = 0, p = q\nhonest move go by A\n  next A when x > 0, end\n', 5, /expected next PLAYER when CONDITION/);
    fails('players: A\nunknown_constants: x\nstate: n = 0, p = q\nhonest move go by A\n  reveal n\n  end\n', 5, /n is not an unknown constant/);
    fails('players: A\nunknown_constants: x\nstate: n = 0, p = q\nhonest move go by A\n  when y > 0\n    end\n', 5, /y after when must be a constant/);
    fails('players: A\nunknown_constants: x\nstate: n = 0, p = q\nhonest move go by A\n  if x > 0\n  end\n', 5, /x is a constant: it can be paid, used after when, or be part of an amount in the state/);
    fails('players: A\nstate: when = 0\nhonest move go by A\n  end\n', 2, /cannot be called when/);
    fails('players: A, B\nstate: n = 2\npayoff: pay A: 1\nhonest move go by A\n  end\n', 3, /payoff: has its lines indented below it/);
    fails('players: A, B\nstate: n = 2\npayoff:\n  pay me: 1\nhonest move go by A\n  end\n', 4, /me only makes sense in a move: nobody moves/);
    fails('players: A, B\nstate: n = 2\npayoff:\n  pay C: 1\nhonest move go by A\n  end\n', 4, /C is not a player/);
    fails('players: A, B\nstate: n = 2\npayoff:\n  pay A: p\nhonest move go by A\n  end\n', 4, /p in a payoff must be/);
    fails('players: A, B\nstate: n = 2\npayoff:\n  if n > 1\n    if n > 2\nhonest move go by A\n  end\n', 5, /expected pay below an if in payoff:/);
    fails('players: A, B\nstate: n = 2\npayoff:\n  if n > 1\nhonest move go by A\n  end\n', 4, /the if needs pay lines/);
    fails('players: A, B\nstate: n = 2\npayoff:\n  if me = A\n    pay A: 1\nhonest move go by A\n  end\n', 4, /me only makes sense in a move/);
    fails('players: A, B\nstate: n = 2\npayoff:\n  next A\nhonest move go by A\n  end\n', 4, /expected pay or if in payoff:/);
    fails('players: A, B\nstate: n = 2\npayoff:\n  pay A: 1\npayoff:\n  pay B: 1\nhonest move go by A\n  end\n', 5, /payoff: is already on line 3/);
    fails('players: A\nstate: n = 0\nhonest move go by A\n  set if n = 0 then\n  end\n', 4, /expected set NAME = value, got ""/);
    fails('players: A\nstate: n = 0\nhonest move go by A\n  set if n = 0 then n = 1 else\n  end\n', 4, /expected set NAME = value, got ""/);
    fails('players: A\nstate: n = 0\nhonest move go by A\n  set if yes then if yes then n = 1\n  end\n', 4, /an if right after then/);
    fails('players: A\nstate: n = 0\nhonest move go by A\n  set n = if yes then 1 else 2\n  end\n', 4, /expected a value/);
    fails('players: A\nstate: n = 0\nhonest move go by A\n  set if yes then m = 1\n  end\n', 4, /m is not in the state/);
    fails('players: A\nstate: n = 0\nhonest move go by A\n  set if x > 0 then n = 1\n  end\n', 4, /unknown name x/);
    fails('players: A\nstate: p = open\nhonest move go by A\n  set if p = open then p = shut else p = open\n  if p = closed\n  end\n', 5, /unknown name closed/);
    fails('players: A\nstate: if = 0\nhonest move go by A\n  end\n', 2, /cannot be called if/);
    fails('players: A\nhonest move go by A\n  set x\n', 3, /expected set NAME = value/);
    fails('players: A\nhonest move go by A\n  pay A 1\n  end\n', 3, /expected pay PLAYER: amount/);
    fails('players: A\nhonest move go by A\n  if (yes\n  end\n', 3, /expected "\)"/);
    fails('players: A\nhonest move go by A\n  if yes yes\n  end\n', 3, /expected the end/);
    fails('players: A\nhonest move go by A\n  if 1 $ 2\n  end\n', 3, /unexpected "\$"/);
    fails('players: A\nhonest: go\nhonest move go by A\n  end\n', 2, /honest move/);
});

test('errors while playing the game out', () => {
    fails('players: A\nstate: n = 1\nhonest move go by A\n  if n\n  end\n', 4, /not yes or no \(at the start\)/);
    fails('players: A\nstate: n = 1\nhonest move go by A\n  if n = yes\n  end\n', 4, /cannot compare 1 with true/);
    fails('players: A\nstate: n = 1\nhonest move go by A\n  if n + yes > 0\n  end\n', 4, /true is not a number/);
    fails('players: A\nstate: n = 0\nhonest move go by A\n  set n = 1 / n\n  end\n', 4, /division by zero/);
    fails('players: A\nstate: n = 0\nhonest move go by A\n  set if n then n = 1\n  end\n', 4, /the condition is 0, not yes or no \(at the start\)/);
    fails('players: A\nstate: n = 0, p = q\nhonest move go by A\n  next p\n', 4, /q is not a player/);
    fails('players: A\nstate: n = 0\npayoff:\n  if n\n    pay A: 1\nhonest move go by A\n  end\n', 4, /the condition is 0, not yes or no \(after go\)/);
    fails('players: A\nunknown_constants: x\nstate: n = 0, p = q\nhonest move go by A\n  pay A: x\n  end\n', 4, /the payoff of A uses x, which is not revealed yet \(after go\)/);
    fails('players: A\nunknown_constants: x\nstate: n = 0, p = q\nhonest move go by A\n  pay A: x\n  when n = 0\n    end\n', 6, /the payoff of A uses x, which is not revealed yet/);
    fails('players: A\nunknown_constants: x\nstate: n = 0, p = q\nhonest move go by A\n  when x\n    end\n', 5, /expected a comparison after when/);
    fails('players: A\nunknown_constants: x\nstate: n = 0, p = q\nhonest move go by A\n  when x > p\n    end\n', 5, /p is q, not a number or an amount \(at the start\)/);
    fails('players: A\nunknown_constants: x\nstate: n = 0, p = q\nhonest move go by A\n  when x > 1 / 3\n    end\n', 5, /the condition has the coefficient 1\/3/);
    fails('players: A\nstate: n = 0, p = q\nhonest move go by A\n  if n = 0\n  set n = 1\n  next try A catch p\n', 6, /q is not a player \(at the start\)/);
    fails('players: A\nstate: b = yes\nhonest move go by A\n  pay A: b\n  end\n', 4, /b is true, not a number/);
    fails('players: A\nconstants: c\nhonest move go by A\n  pay A: 1 / (c + 1)\n  end\n', 4, /divided by a number other than 0 or a product of constants/);
    fails('players: A\nconstants: c\nhonest move go by A\n  pay A: 1 / (c - c)\n  end\n', 4, /divided by a number other than 0/);
    fails('players: A\nconstants: c\nhonest move go by A\n  pay A: 1 / c\n  end\n', 4, /divided by constants in a game with condition nodes or unknown constants/);
    fails('players: A\nconstants: c\nhonest move go by A\n  end\npayoff:\n  pay A: 2 / c\n', 6, /divided by constants in a game with/);
    fails('players: A\nconstants: c\nunknown_constants: u\nhonest move go by A\n  pay A: 1 / (3 * c)\n  end\n', 4, /1\/3/);
    fails('players: A\nconstants: c\nhonest move go by A\n  pay A: c / 3\n  end\n', 3, /1\/3/);
    fails('players: A\nstate: n = 2\nhonest move square by A\n  set n = n * n\n  next A\n', 4, /larger than 2\^64 \(after square square square square square square\)/);
    fails('players: A\nstate: n = 1\nhonest move halve by A\n  set n = n / 3\n  next A\n', 4, /larger than 2\^64/);
});

test('move names can have + and - after the first character', () => {
    const { text } = compileRules('players: A, B\nhonest move U+ by A\n  next B\nhonest move U- by B\n  end\nmove go-on_2 by A\n  end\n');
    assert.equal(text.slice(text.indexOf('\nA\n') + 1), 'A\n  honest U+ -> B\n    honest U- -> A: 0, B: 0\n  go-on_2 -> A: 0, B: 0\n');
});

test('payoffs divided by products of constants', () => {
    // (CheckMate reads / only in games with condition nodes or unknowns)
    const { text } = compileRules('players: A\nconstants: c, d\nunknown_constants: u\nhonest move go by A\n  pay A: (c + 2 * d) * d / (2 * c * d) - d / c * c\n  end\n');
    assert.equal(text.slice(text.indexOf('\nA\n') + 1), 'A\n  honest go -> A: 0.5 + d / c - d\n');
});

test('honest_utility lines are copied', () => {
    const { text } = compileRules('players: A\nhonest_utility: A: 1\nhonest move go by A\n  end\n');
    assert.ok(text.startsWith('players: A\nhonest_utility: A: 1\n'));
});

test('amounts in the state', () => {
    // all values from the state before the move: y gets the old x
    let { text } = compileRules('players: A, B\nconstants: c, d\nstate: x = c + 1, y = 0\nhonest move go by A\n' +
        '  set x = x * 2 + d, y = x\n  pay A: x\n  next B\nhonest move stop by B\n  pay B: x - y, A: y / 2\n  end\n');
    assert.equal(text.slice(text.indexOf('\nA\n') + 1), 'A\n  honest go -> B\n    honest stop -> A: 1.5 * c + 1.5, B: c + 1 + d\n');
    // indexed, filled in after when, and with an unknown once it is revealed (also by the move's own condition node)
    ({ text } = compileRules('players: A, B\nconstants: c\nunknown_constants: u\nstate: x[p] = c for p in players\n' +
        'honest move go by A\n  set x[me] = u - x[B]\n  when u > 0\n    set x[B] = 2 * u\n    next B\n  when u <= 0\n    end\n' +
        'honest move stop by B\n  when x[A] > x[B]\n    pay B: x[A] / c\n    end\n  when x[A] <= x[B]\n    end\n'));
    assert.equal(text.slice(text.indexOf('\nA\n') + 1), `A
  honest go -> ?
    if u > 0 -> B
      honest stop -> ?
        if u - c > 2 * u -> A: 0, B: u / c - 1
        if u - c <= 2 * u -> A: 0, B: 0
    if u <= 0 -> A: 0, B: 0
`);
    // an amount that is a number after all is a number
    ({ text } = compileRules('players: A\nconstants: c\nstate: x = c, n = 0\nhonest move go by A\n  if n = 0\n  set n = x - c + 1\n  next A\n' +
        'honest move stop by A\n  if n = 1\n  end\n'));
    assert.ok(text.includes('honest stop -> A: 0'));
});

test('errors with amounts in the state', () => {
    fails('players: A\nconstants: c\nstate: x = c\nhonest move go by A\n  if x > 0\n  end\n', 5, /x is an amount \(c\): its value is not known while the tree is built, so > cannot compare it/);
    fails('players: A\nconstants: c\nstate: x = c\nhonest move go by A\n  if x = x\n  end\n', 5, /so = cannot compare it/);
    fails('players: A\nconstants: c\nhonest move go by A\n  if c > 0\n  end\n', 4, /c is a constant: it can be paid, used after when, or be part of an amount in the state/);
    fails('players: A\nconstants: c\nstate: n = 0\nhonest move go by A\n  set if c > 0 then n = 1\n  end\n', 5, /c is a constant/);
    fails('players: A\nconstants: c\nstate: x = c\nstate: s[i] = 0 for i in 0..1\nhonest move go by A\n  set s[x] = 1\n  end\n', 6, /s\[c\] is not in the state/);
    fails('players: A\nconstants: c\nstate: x = c, n = -x\nhonest move go by A\n  next x\n', 5, /c is not a player/);
    fails('players: A\nconstants: c\nstate: x = c, n = 0\nhonest move go by A\n  pay A: n\n  set n = size(x)\n  end\n', 6, /size\(c\): c is not a set of players/);
    fails('players: A\nunknown_constants: u\nstate: x = u\nhonest move go by A\n  end\n', 3, /x would be an amount with u, which is not revealed yet \(at the start\)/);
    fails('players: A, B\nunknown_constants: u, v\nstate: x = 0\nhonest move go by A\n  set x = v\n  reveal u\n  next B\nhonest move stop by B\n  end\n', 5, /x would be an amount with v, which is not revealed yet/);
    fails('players: A\nconstants: c\nstate: x = 1 / c\nhonest move go by A\n  end\n', 3, /divided by constants in a game with condition nodes or unknown constants/);
    fails('players: A\nconstants: a, b, c, d, e\nstate: x = 1\nhonest move go by A\n  set x = x * (a + b + c + d + e)\n  next A\n', 5, /an amount in the state gets more than 1000 terms \(after go go go go go go go go go\)/);
    fails('players: A\nconstants: c\nstate: x = c\nhonest move go by A\n  set x = x * 1000000\n  next A\n', 5, /a number in an amount in the state gets larger than 2\^64/);
    fails('players: A\nconstants: c\nunknown_constants: u\nstate: x = 1 / (c + 1)\nhonest move go by A\n  end\n', 4, /divided by a number other than 0 or a product of constants/);
});

test('every example compiles', () => {
    for (const name of ['loan', 'loan_with_deposit', 'market_entry', 'closing_channel', 'centipede', 'routing', 'closing', 'devcon_auction', 'fAsset-simplified-minting', 'makerDAO']) {
        const { text, leaves } = compileRules(readFileSync(`examples/readable/${name}.rules`, 'utf8'));
        assert.ok(leaves > 0 && text.includes('honest'), name);
    }
});

test('rules are told apart from game trees', () => {
    assert.ok(looksLikeRules('players: A\nmove go by A\n  end\n'));
    assert.ok(looksLikeRules('players: A\nhonest move go by A\n  end\n'));
    assert.ok(!looksLikeRules('players: A\n\nA\n  honest move -> A: 1\n'));
    assert.ok(!looksLikeRules('players: A\n\nA\n  movement -> A: 1\n'));
});
