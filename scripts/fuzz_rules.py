#!/usr/bin/env python3
# Fuzz the rules compiler (scripts/rules.mjs): random rules are compiled, and the tree they give must be the one
# that playing them out here gives, with payoffs compared exactly at random values of the constants.
# Run from the repo root: scripts/fuzz_rules.py [--num N] [--seed S]

import argparse
import copy
import itertools
import json
import os
import random
import re
import shlex
import subprocess
import sys
from fractions import Fraction

SCRIPTS = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, SCRIPTS)
from fuzz import unique_file

MAX_DEPTH = 100


class Bug(Exception):
    pass


# an error the compiler must report: a part of its message, and its line
# a game too large to be worth comparing: the fuzzer goes on with the next one
class TooBig(Exception):
    pass


MAX_COMPARED = 2000
# honest histories multiply at condition nodes, and checkmate-convert and CheckMate list them all
MAX_HISTORIES = 1000


class Expected(Exception):
    def __init__(self, message, line):
        super().__init__(message)
        self.message, self.line = message, line


def run(cmd, check_rc=True, timeout=None):
    p = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, universal_newlines=True,
                       timeout=timeout or args.tout)
    if p.returncode < 0 or (check_rc and p.returncode != 0):
        raise Bug("%s failed with %d:\n%s%s\ncommand: %s" % (cmd[0], p.returncode, p.stdout[-2000:], p.stderr[-2000:],
                                                           " ".join(shlex.quote(c) for c in cmd)))
    return p


# ---- expressions: ("num", Fraction), ("id", name), ("neg", e), ("not", e), ("bin", op, l, r), indexed state
# ("idx", name, [index, ...]), and ("call", "prev" or "next", player) ----

PREC = {"or": 1, "and": 2, "in": 4, "=": 4, "!=": 4, "<": 4, "<=": 4, ">": 4, ">=": 4, "+": 5, "-": 5, "*": 6, "/": 6}


def show(e, rng, outer=0):
    """The expression as text, with the parentheses that precedence needs, and now and then more."""
    kind = e[0]
    if kind == "num":
        text, prec = str(e[1]) if e[1].denominator == 1 else "%g" % float(e[1]), 9
    elif kind == "id":
        text, prec = e[1], 9
    elif kind == "idx":
        text, prec = e[1] + "".join("[%s]" % show(a, rng) for a in e[2]), 9
    elif kind == "call":
        text, prec = "%s(%s)" % (e[1], show(e[2], rng)), 9
    elif kind == "neg":
        # - applies to what follows directly: a name, a number, or parentheses
        text, prec = "-" + show(e[1], rng, 9), 9
    elif kind == "not":
        text, prec = "not " + show(e[1], rng, 3), 3
    else:
        op, prec = e[1], PREC[e[1]]
        # comparisons do not chain; the other operators group to the left
        right = prec + 1 if prec == 4 or op in ("-", "/", "+", "*", "and", "or") else prec
        text = "%s %s %s" % (show(e[2], rng, prec + 1 if prec == 4 else prec), op, show(e[3], rng, right))
    if prec < outer or (kind != "id" and kind != "num" and rng.random() < 0.1):
        text = "(" + text + ")"
    return text


MAX_NUMBER = 2**64


def text_of(v):
    """A value as it shows in an index or a move name: A, 0, -1, yes."""
    if isinstance(v, bool):
        return "true" if v else "false"
    if isinstance(v, Fraction):
        return str(v.numerator) if v.denominator == 1 else "%s/%s" % (v.numerator, v.denominator)
    return v


MAX_TERMS = 1000


class Amount:
    """An amount in the state, simplified as the compiler does it, but written independently: a sum of terms, each a
    coefficient times a product of powers of constants and infinitesimals (a power can be negative: divided)."""
    def __init__(self, terms):
        # {((name, power), ...) sorted by name: coefficient other than 0}
        self.terms = {k: c for k, c in terms.items() if c != 0}

    @staticmethod
    def of(v):
        return v if isinstance(v, Amount) else Amount({(): v})

    @staticmethod
    def symbol(name):
        return Amount({((name, 1),): Fraction(1)})

    def add(self, o):
        terms = dict(self.terms)
        for k, c in o.terms.items():
            terms[k] = terms.get(k, 0) + c
        return Amount(terms)

    def neg(self):
        return Amount({k: -c for k, c in self.terms.items()})

    def mul(self, o):
        terms = {}
        for k1, c1 in self.terms.items():
            for k2, c2 in o.terms.items():
                powers = dict(k1)
                for x, n in k2:
                    powers[x] = powers.get(x, 0) + n
                k = tuple(sorted((x, n) for x, n in powers.items() if n))
                terms[k] = terms.get(k, 0) + c1 * c2
        return Amount(terms)

    def inverse(self):
        (k, c), = self.terms.items()
        return Amount({tuple((x, -n) for x, n in k): 1 / c})

    def at(self, point):
        total = Fraction(0)
        for k, c in self.terms.items():
            for x, n in k:
                c = c * point[x] ** n
            total += c
        return total


def key(e, env, line):
    return e[1] + "".join("[%s]" % text_of(value(a, env, line)) for a in e[2])


def value(e, env, line):
    """The value of a state expression: a bool, a Fraction, or a name. As in the compiler, and and or stop early,
    and a number larger than 2^64 is an error at `line`."""
    kind = e[0]
    if kind == "num":
        return e[1]
    if kind == "id":
        return env[e[1]]
    if kind == "idx":
        return env[key(e, env, line)]
    if kind == "call" and e[1] == "size":
        return Fraction(len(value(e[2], env, line)))
    if kind == "call":
        players = env["players"]
        i = players.index(value(e[2], env, line))
        return players[(i + (1 if e[1] == "next" else -1)) % len(players)]
    if kind == "neg":
        v = value(e[1], env, line)
        return v.neg() if isinstance(v, Amount) else -v
    if kind == "not":
        return not value(e[1], env, line)
    op = e[1]
    if op == "and":
        return value(e[2], env, line) and value(e[3], env, line)
    if op == "or":
        return value(e[2], env, line) or value(e[3], env, line)
    l, r = value(e[2], env, line), value(e[3], env, line)
    if isinstance(l, Amount) or isinstance(r, Amount):
        # (the generator only adds, subtracts, multiplies and divides them, and divides only by constants)
        a, b = Amount.of(l), Amount.of(r)
        v = a.add(b) if op == "+" else a.add(b.neg()) if op == "-" else a.mul(b) if op == "*" else a.mul(b.inverse())
        if any(abs(c.numerator) > MAX_NUMBER or c.denominator > MAX_NUMBER for c in v.terms.values()):
            raise Expected("a number in an amount in the state gets larger than 2^64", line)
        if len(v.terms) > MAX_TERMS:
            raise Expected("an amount in the state gets more than", line)
        # (an amount without constants is a number)
        return v if any(v.terms) else v.terms.get((), Fraction(0))
    if op in ("+", "-", "*"):
        v = {"+": lambda: l + r, "-": lambda: l - r, "*": lambda: l * r}[op]()
        if abs(v.numerator) > MAX_NUMBER or v.denominator > MAX_NUMBER:
            raise Expected("a number in the state gets larger than 2^64", line)
        return v
    return {"in": lambda: l in r, "=": lambda: l == r, "!=": lambda: l != r, "<": lambda: l < r, "<=": lambda: l <= r,
            ">": lambda: l > r, ">=": lambda: l >= r}[op]()


def amount(e, env, point):
    """The value of a payoff expression at `point`, the values of the constants and infinitesimals."""
    kind = e[0]
    if kind == "num":
        return e[1]
    if kind == "id":
        v = point[e[1]] if e[1] in point else env[e[1]]
        return v.at(point) if isinstance(v, Amount) else v
    if kind == "idx":
        v = env[key(e, env, 0)]
        return v.at(point) if isinstance(v, Amount) else v
    if kind == "call":
        return value(e, env, 0)
    if kind == "neg":
        return -amount(e[1], env, point)
    op, l, r = e[1], amount(e[2], env, point), amount(e[3], env, point)
    return {"+": lambda: l + r, "-": lambda: l - r, "*": lambda: l * r, "/": lambda: l / r}[op]()


# ---- random rules ----

class Move:
    def __init__(self, name, players, honest, description):
        self.name, self.players, self.honest, self.description = name, players, honest, description
        self.conditions, self.sets, self.pays, self.end, self.or_end = [], [], [], False, False
        # the players after next: one, or several for next try ... catch ...
        self.next: list = []
        # set lines: ("assign", [(name, e), ...]) or ("if", condition, [(name, e), ...], else), where else is None or
        # a set line again
        # the lines of the move, its conditions, its set lines, and its next line
        self.line, self.condition_lines, self.set_lines, self.next_line = 0, [], [], 0
        # a condition node after the move: the unknowns after reveal (and its line), and the cases (when), written as
        # blocks or on one line (next PLAYER when CONDITION, ...)
        self.reveals, self.reveal_line, self.cases, self.one_line = [], 0, [], False
        # parameters: (name, domain as written, [(value as written, value), ...]); bind: their values in an instance
        self.params, self.bind = [], {}


class Case:
    """A case of a move: when [NAME:] CONDITION (None: true, for reveal without cases), with what follows it."""
    def __init__(self, name, when, description=""):
        self.name, self.when, self.description = name, when, description
        self.sets, self.pays, self.end, self.next, self.or_end = [], [], False, [], False
        self.line, self.set_lines, self.next_line = 0, [], 0


def gen_rules(rng):
    players = rng.choice([["A", "B"], ["Ann", "Bob"], ["A", "B", "C"]])
    two = len(players) == 2
    constants = ["c%d" % i for i in range(rng.randint(1, 3))]
    infinitesimals = ["e%d" % i for i in range(rng.choice([0, 0, 1]))]
    unknown_constants = ["u%d" % i for i in range(rng.choice([0, 0, 1, 2]))]
    unknown_infinitesimals = ["w0"] if unknown_constants and rng.random() < 0.2 else []
    unknowns = unknown_constants + unknown_infinitesimals
    bools = ["b%d" % i for i in range(rng.randint(0, 2))]
    ints = ["n%d" % i for i in range(rng.randint(0, 2))]
    phases = ["p0", "p1", "p2"] if rng.random() < 0.5 else []
    clock = rng.random() < 0.85
    limit = rng.randint(1, 4)
    state = {}
    for b in bools:
        state[b] = ("id", rng.choice(["yes", "no", "true", "false"]))
    for n in ints:
        state[n] = ("num", Fraction(rng.randint(0, 3)))
    if phases:
        state["ph"] = ("id", rng.choice(phases))
    if clock:
        state["t"] = ("num", Fraction(0))
    # a player in the state, so that indices can depend on the state
    if rng.random() < 0.4:
        state["pl"] = ("id", rng.choice(players))
    # an amount in the state (over constants and infinitesimals), and amounts by player
    amounts = rng.random() < 0.5
    if amounts:
        state["a0"] = ("bin", "+", ("id", rng.choice(constants + infinitesimals)), ("num", Fraction(rng.randint(0, 3))))
    # indexed state, as (declaration, its entries): numbers by player, yes/no by two players, numbers by number
    indexed = {}
    if rng.random() < 0.4:
        k = rng.randint(0, 2)
        indexed["cnt"] = ("cnt[p] = %d for p in players" % k, {"cnt[%s]" % p: Fraction(k) for p in players})
    if rng.random() < 0.3:
        indexed["seen"] = ("seen[p][q] = p = q for p, q in players",
                           {"seen[%s][%s]" % (p, q): p == q for p in players for q in players})
    if rng.random() < 0.3:
        c = rng.choice(constants)
        indexed["amt"] = ("amt[p] = 2 * %s for p in players" % c, {"amt[%s]" % p: ("amount", ("bin", "*", ("num", Fraction(2)), ("id", c)))
                                                                for p in players})
    lo, hi = rng.randint(-1, 0), rng.randint(1, 2)
    if rng.random() < 0.3:
        indexed["slot"] = ("slot[i] = i + 1 for i in %d..%d" % (lo, hi),
                           {"slot[%d]" % i: Fraction(i + 1) for i in range(lo, hi + 1)})
    # the parameters of the move being made: numbers (in lo..hi), players, and yes/no
    scope = {"nums": [], "players": [], "bools": [], "sets": []}

    def player_expr(in_move, d=1):
        options = players + scope["players"] * 2 + (["me"] * 2 if in_move else []) + (["other"] if in_move and two else []) + \
            (["pl"] * 2 if "pl" in state else [])
        if d > 0 and rng.random() < 0.3:
            return ("call", rng.choice(["prev", "next"]), player_expr(in_move, d - 1))
        return ("id", rng.choice(options))

    def num_leaf(in_move):
        r = rng.random()
        if r < 0.15 and "cnt" in indexed:
            return ("idx", "cnt", [player_expr(in_move)])
        if r < 0.25 and "slot" in indexed:
            return ("idx", "slot", [("id", rng.choice(scope["nums"])) if scope["nums"] and rng.random() < 0.5
                                    else ("num", Fraction(rng.randint(0, hi)))])
        if r < 0.35 and scope["nums"]:
            return ("id", rng.choice(scope["nums"]))
        if r < 0.45 and scope["sets"]:
            return ("call", "size", ("id", rng.choice(scope["sets"])))
        return ("id", rng.choice(ints)) if ints and rng.random() < 0.6 else ("num", Fraction(rng.randint(0, 4)))

    def num_expr(d, in_move=True):
        if d <= 0 or rng.random() < 0.5:
            return num_leaf(in_move)
        if rng.random() < 0.1:
            return ("neg", num_expr(d - 1, in_move))
        return ("bin", rng.choice(["+", "-", "*"]), num_expr(d - 1, in_move), num_expr(d - 1, in_move))

    def bool_expr(d, in_move):
        options = ["lit", "cmp"] + (["var"] * 2 if bools or scope["bools"] else []) + (["phase"] if phases else []) + \
            (["me"] if in_move else []) + (["seen"] if "seen" in indexed else []) + (["who"] if scope["players"] else []) + \
            (["member"] * 2 + ["same"] if scope["sets"] else [])
        if d > 0:
            options += ["not", "and", "or"]
        kind = rng.choice(options)
        if kind == "lit":
            return ("id", rng.choice(["yes", "no"]))
        if kind == "var":
            return ("id", rng.choice(bools + scope["bools"]))
        if kind == "seen":
            return ("idx", "seen", [player_expr(in_move), player_expr(in_move)])
        if kind == "member":
            return ("bin", "in", player_expr(in_move), ("id", rng.choice(scope["sets"])))
        if kind == "same":
            return ("bin", rng.choice(["=", "!="]), ("id", rng.choice(scope["sets"])), ("id", rng.choice(scope["sets"])))
        if kind == "who":
            return ("bin", rng.choice(["=", "!="]), ("id", rng.choice(scope["players"])), player_expr(in_move))
        if kind == "cmp":
            return ("bin", rng.choice(["<", "<=", ">", ">=", "=", "!="]), num_expr(1, in_move), num_expr(1, in_move))
        if kind == "phase":
            return ("bin", rng.choice(["=", "!="]), ("id", "ph"), ("id", rng.choice(phases)))
        if kind == "me":
            return ("bin", rng.choice(["=", "!="]), ("id", "me"), ("id", rng.choice(players)))
        if kind == "not":
            return ("not", bool_expr(d - 1, in_move))
        return ("bin", kind, bool_expr(d - 1, in_move), bool_expr(d - 1, in_move))

    pool = bools + ints + (["ph"] if phases else []) + (["pl"] if "pl" in state else []) + (["a0"] if amounts else []) + list(indexed)

    # an amount: constants, infinitesimals, numbers, amounts in the state, and (seldom) unknowns, which the state can
    # hold only once they are revealed
    def amount_leaf():
        r = rng.random()
        if r < 0.25 and amounts:
            return ("id", "a0")
        if r < 0.4 and "amt" in indexed:
            return ("idx", "amt", [player_expr(True)])
        if r < 0.5 and ints:
            return ("id", rng.choice(ints))
        if r < 0.6 and unknowns:
            return ("id", rng.choice(unknowns))
        if r < 0.7:
            return ("num", Fraction(rng.randint(0, 5)))
        return ("id", rng.choice(constants + infinitesimals))

    def amount_expr(d):
        if d <= 0 or rng.random() < 0.4:
            return amount_leaf()
        r = rng.random()
        if r < 0.15:
            return ("neg", amount_expr(d - 1))
        if r < 0.35:
            # (CheckMate does not multiply infinitesimals with each other: only by constants and numbers)
            factor = ("id", rng.choice(constants)) if rng.random() < 0.6 else ("num", Fraction(rng.randint(-3, 3)))
            return ("bin", "*", factor, amount_expr(d - 1)) if rng.random() < 0.5 else ("bin", "*", amount_expr(d - 1), factor)
        if r < 0.45 and unknowns:
            # (divided by constants only in games with condition nodes or unknowns)
            return ("bin", "/", amount_expr(d - 1), ("id", rng.choice(constants)))
        return ("bin", rng.choice(["+", "-"]), amount_expr(d - 1), amount_expr(d - 1))

    def assignment(v):
        # (often indexed by the player in the state, which the same set line may change: the index is from the state
        # before the move)
        index = lambda: ("id", "pl") if "pl" in state and rng.random() < 0.5 else player_expr(True)
        if v == "cnt":
            return (("idx", "cnt", [index()]), num_expr(1))
        if v == "seen":
            return (("idx", "seen", [index(), player_expr(True)]), bool_expr(1, True))
        if v == "pl":
            return ("pl", player_expr(True))
        if v == "slot":
            return (("idx", "slot", [("num", Fraction(rng.randint(lo, hi)))]), num_expr(1))
        if v == "amt":
            return (("idx", "amt", [index()]), amount_expr(2))
        if v == "a0":
            return ("a0", amount_expr(2))
        return (v, ("id", rng.choice(phases)) if v == "ph" else bool_expr(1, True) if v in bools else num_expr(1))

    # set if ... then ... [else ...], where else can be followed by an if again
    def if_line(d):
        r = rng.random()
        rest = None if r < 0.35 else if_line(d - 1) if d > 0 and r < 0.6 else \
            ("assign", [assignment(v) for v in rng.sample(pool, rng.randint(1, len(pool)))])
        return ("if", bool_expr(1, True), [assignment(v) for v in rng.sample(pool, rng.randint(1, len(pool)))], rest)

    def next_players():
        return [player_expr(True) for _ in range(rng.choice([1, 1, 1, 2, 2, 3]))]

    def payee(in_move=True):
        return player_expr(in_move) if rng.random() < 0.3 else rng.choice(players + (["me"] + (["other"] if two else []) if in_move else []))

    # what goes after for: the name v, over the players or (for slot) numbers; v is in scope while `make` runs
    def with_for(make, numbers=False):
        kind = "nums" if numbers else "players"
        values = [(str(i), Fraction(i)) for i in range(lo, hi + 1)] if numbers else [(p, p) for p in players]
        scope[kind].append("v")
        made = make()
        scope[kind].remove("v")
        return ("v", "%d..%d" % (lo, hi) if numbers else "players", values), made

    # set ... for v in DOMAIN
    def for_line():
        if "slot" in indexed and rng.random() < 0.3:
            spec, inner = with_for(lambda: ("assign", [(("idx", "slot", [("id", "v")]), num_expr(1))]), True)
        else:
            spec, inner = with_for(lambda: if_line(1) if rng.random() < 0.4 else
                                   ("assign", [assignment(t) for t in rng.sample(pool, rng.randint(1, len(pool)))]))
        return ("for",) + spec + (inner,)

    # pay ... for v in DOMAIN
    def for_pays(in_move=True):
        spec, pays = with_for(lambda: [(payee(in_move), pay_expr(rng.randint(0, 2), in_move)) for _ in range(rng.randint(1, 2))])
        return ("for",) + spec + (pays,)

    # conditions that exclude each other and cover all cases, as CheckMate's validation wants them
    def partition():
        side = ("id", rng.choice(unknowns + constants)) if rng.random() < 0.8 else pay_expr(1)
        # (often with a number in the state, which is filled in when the tree is built)
        other = ("bin", rng.choice(["+", "*"]), ("id", rng.choice(ints)), pay_expr(0)) if ints and rng.random() < 0.5 else pay_expr(1)
        a = ("bin", rng.choice(["<", "<=", ">", ">=", "=", "!="]), side, other)
        r = rng.random()
        if r < 0.35:
            return [a, ("not", a)]
        if r < 0.6:
            return [("bin", op, a[2], a[3]) for op in ("<", "=", ">")]
        if r < 0.8:
            b = ("bin", rng.choice(["<", ">="]), ("id", rng.choice(unknowns)), ("num", Fraction(rng.randint(-2, 2))))
            return [("bin", "and", a, b), ("bin", "and", a, ("not", b)), ("not", a)]
        return [("bin", "or", a, ("id", "no")), ("bin", "and", ("not", a), ("id", "yes"))]

    # a condition node after move m: a reveal without cases, cases on one line, or cases as blocks
    def condition_node(m):
        m.reveals = rng.sample(unknowns, rng.randint(0, len(unknowns)))
        kind = rng.choice(["bare", "line", "blocks", "blocks"])
        if kind == "bare":
            m.reveals = m.reveals or [rng.choice(unknowns)]
            return
        m.one_line = kind == "line"
        names = rng.random() < 0.3
        # conditions use the state before the move: make the move change a number they may use
        if ints and rng.random() < 0.6:
            n = rng.choice(ints)
            m.sets.append(("assign", [(n, ("bin", "+", ("id", n), ("num", Fraction(rng.randint(1, 3)))))]))
        for i, when in enumerate(partition()):
            c = Case("k%d" % i if names and rng.random() < 0.7 else "", when,
                     "" if m.one_line or rng.random() < 0.8 else "case %d" % i)
            # (a move that ends keeps ending, so that the clock still ends the game)
            c.end = m.end or rng.random() < 0.2
            if not c.end:
                c.next, c.or_end = next_players(), rng.random() < 0.5
            if not m.one_line:
                if pool and rng.random() < 0.4:
                    c.sets.append(if_line(1) if rng.random() < 0.4 else for_line() if indexed and rng.random() < 0.3 else
                                  ("assign", [assignment(v) for v in rng.sample(pool, rng.randint(1, len(pool)))]))
                for _ in range(rng.choice([0, 0, 1, 2])):
                    c.pays.append((payee(), pay_expr(rng.randint(0, 2))) if rng.random() < 0.85 else for_pays())
            m.cases.append(c)
        m.end, m.next, m.or_end = False, [], False

    def pay_expr(d, in_move=True):
        if d <= 0 or rng.random() < 0.35:
            r = rng.random()
            if r < 0.5:
                return ("id", rng.choice(constants + infinitesimals + unknowns))
            if r < 0.65 and ints:
                return ("id", rng.choice(ints))
            if r < 0.72 and (amounts or "amt" in indexed):
                return ("id", "a0") if amounts and (rng.random() < 0.5 or "amt" not in indexed) else ("idx", "amt", [player_expr(in_move)])
            if r < 0.75:
                return num_leaf(in_move)
            return ("num", Fraction(rng.choice([0, 1, 2, 3, 10])) / rng.choice([1, 1, 2, 4, 5]))
        r = rng.random()
        if r < 0.1:
            return ("neg", pay_expr(d - 1, in_move))
        if r < 0.2:
            return ("bin", "/", pay_expr(d - 1, in_move), ("num", Fraction(rng.choice([1, 2, 4, 5, 8]))))
        if r < 0.25 and constants and unknowns:
            # divided by a product of constants (which are not 0 at the point), which CheckMate reads only in games
            # with condition nodes or unknowns
            by = ("id", rng.choice(constants))
            if rng.random() < 0.3:
                by = ("bin", "*", ("num", Fraction(rng.choice([2, 4, 5]))), by)
            return ("bin", "/", pay_expr(d - 1, in_move), by)
        if r < 0.35:
            # products of constants (CheckMate does not multiply infinitesimals with each other)
            factor = ("id", rng.choice(constants)) if rng.random() < 0.6 else ("num", Fraction(rng.randint(-3, 3)))
            return ("bin", "*", factor, pay_expr(d - 1, in_move)) if rng.random() < 0.5 else ("bin", "*", pay_expr(d - 1, in_move), factor)
        return ("bin", rng.choice(["+", "-"]), pay_expr(d - 1, in_move), pay_expr(d - 1, in_move))

    moves = []
    for _ in range(rng.randint(2, 6)):
        who = rng.sample(players, rng.randint(1, len(players)))
        m = Move(rng.choice(["go", "stop", "up", "down", "wait", "left", "right", "pass", "take", "fold", "U+", "U-", "a-b"]), who, rng.random() < 0.75,
                 rng.choice(["", "", "", "the %s move" % rng.choice(["first", "last", "odd"]), "a < b & c"]))
        # parameters, in scope while the move is made
        scope.update(nums=[], players=[], bools=[], sets=[])
        if rng.random() < 0.3:
            for name in rng.sample(["k", "q", "f", "g", "h"], rng.randint(1, 2)):
                if name == "k":
                    a = rng.randint(lo, hi - 1)
                    m.params.append(("k", "%d..%d" % (a, a + 1), [(str(i), Fraction(i)) for i in (a, a + 1)]))
                    scope["nums"].append("k")
                elif name == "q":
                    m.params.append(("q", "players", [(p, p) for p in players]))
                    scope["players"].append("q")
                    if rng.random() < 0.3:
                        m.players = ["q"]
                elif name in ("g", "h"):
                    subsets = [c for size in range(len(players) + 1) for c in itertools.combinations(players, size)]
                    m.params.append((name, "subsets of players", [("+".join(c) or "none", frozenset(c)) for c in subsets]))
                    scope["sets"].append(name)
                else:
                    words = rng.choice([["yes", "no"], ["true", "false"], ["no"]])
                    m.params.append(("f", ", ".join(words), [(w, w in ("yes", "true")) for w in words]))
                    scope["bools"].append("f")
        m.end = rng.random() < 0.35
        for _ in range(rng.choice([0, 0, 1, 1, 2])):
            m.conditions.append(bool_expr(rng.randint(0, 2), True))
        if clock:
            m.conditions.append(("bin", "<", ("id", "t"), ("num", Fraction(limit))) if not m.end or rng.random() < 0.3
                                else ("bin", ">=", ("id", "t"), ("num", Fraction(rng.randint(0, limit)))))
        targets = rng.sample(pool, rng.randint(0, len(pool)))
        assignments = [assignment(v) for v in targets]
        if clock and not m.end:
            assignments.append(("t", ("bin", "+", ("id", "t"), ("num", Fraction(1)))))
        rng.shuffle(assignments)
        if assignments:
            m.sets.append(("assign", assignments))
        if pool:
            for _ in range(rng.choice([0, 1, 1, 2])):
                m.sets.append(if_line(2))
            if indexed and rng.random() < 0.4:
                m.sets.append(for_line())
        rng.shuffle(m.sets)
        for _ in range(rng.choice([0, 1, 1, 2, 3])):
            m.pays.append((payee(), pay_expr(rng.randint(0, 3))) if rng.random() < 0.85 else for_pays())
        if not m.end:
            m.next, m.or_end = next_players(), rng.random() < 0.5
        if unknowns and rng.random() < 0.35:
            condition_node(m)
        moves.append(m)
    scope.update(nums=[], players=[], bools=[], sets=[])
    # usually a way to end the game for every player, so that most games end
    if rng.random() < 0.85:
        m = Move("quit", list(players), rng.random() < 0.6, "")
        m.end = True
        # sometimes only before the clock runs out, so that players can be left without a move (see next ... or end)
        if clock and rng.random() < 0.6:
            m.conditions.append(("bin", "<", ("id", "t"), ("num", Fraction(limit))))
        moves.append(m)
    rng.shuffle(moves)
    # payoff: [condition or None, [(player, amount), or a pay line with for, ...], line of the condition, for after if or
    # None], added at every leaf
    payoff = []
    if rng.random() < 0.5:
        for _ in range(rng.randint(1, 4)):
            rule = lambda: [bool_expr(rng.randint(0, 2), False) if rng.random() < 0.7 else None,
                            [(payee(False), pay_expr(rng.randint(0, 2), False)) if rng.random() < 0.8 else for_pays(False)
                             for _ in range(rng.randint(1, 2))], 0, None]
            if rng.random() < 0.25:
                spec, made = with_for(lambda: [bool_expr(rng.randint(0, 2), False),
                                               [(payee(False), pay_expr(rng.randint(0, 2), False)) for _ in range(rng.randint(1, 2))]])
                payoff.append(made + [0, spec])
            else:
                payoff.append(rule())
    # the compiler takes a name compared with that is never assigned for a misspelling, so compare with assigned ones
    if phases:
        def phases_set(line):
            if line is None:
                return set()
            if line[0] == "assign":
                return {e[1] for v, e in line[1] if v == "ph"}
            if line[0] == "for":
                return phases_set(line[4])
            return {e[1] for v, e in line[2] if v == "ph"} | phases_set(line[3])
        assigned = {state["ph"][1]} | {p for m in moves for t in [m] + m.cases for line in t.sets for p in phases_set(line)}

        def known(e):
            if e[0] == "bin" and e[2] == ("id", "ph") and e[3][1] not in assigned:
                return ("bin", e[1], e[2], state["ph"])
            if e[0] == "bin":
                return ("bin", e[1], known(e[2]), known(e[3]))
            return (e[0], known(e[1])) if e[0] in ("neg", "not") else e

        def known_line(line):
            if line is None:
                return None
            if line[0] == "assign":
                return ("assign", [(v, known(e)) for v, e in line[1]])
            if line[0] == "for":
                return line[:4] + (known_line(line[4]),)
            return ("if", known(line[1]), [(v, known(e)) for v, e in line[2]], known_line(line[3]))
        for m in moves:
            m.conditions = [known(c) for c in m.conditions]
            for t in [m] + m.cases:
                t.sets = [known_line(line) for line in t.sets]
        for rule in payoff:
            if rule[0] is not None:
                rule[0] = known(rule[0])
    return {"indexed": indexed, "payoff": payoff, "players": players, "constants": constants, "infinitesimals": infinitesimals, "state": state,
            "unknown_constants": unknown_constants, "unknown_infinitesimals": unknown_infinitesimals, "unknowns": unknowns,
            "start": rng.choice(players), "moves": moves, "initial": [c + " > 0" for c in constants if rng.random() < 0.5]}


def show_set(line, rng):
    # (indexed state set without parentheses around it)
    target = lambda v: v if isinstance(v, str) else v[1] + "".join("[%s]" % show(a, rng) for a in v[2])
    assignments = lambda pairs: ", ".join("%s = %s" % (target(v), show(e, rng)) for v, e in pairs)
    if line[0] == "assign":
        return assignments(line[1])
    if line[0] == "for":
        return "%s for %s in %s" % (show_set(line[4], rng), line[1], line[2])
    return "if %s then %s%s" % (show(line[1], rng), assignments(line[2]),
                                " else " + show_set(line[3], rng) if line[3] else "")


def show_who(who, rng):
    return who if isinstance(who, str) else show(who, rng)


def show_pays(pays, rng):
    """Pay lines: pairs (player, amount) on one line, or with for on lines of their own."""
    plain = [p for p in pays if p[0] != "for"]
    lines = [", ".join("%s: %s" % (show_who(who, rng), show(e, rng)) for who, e in plain)] if plain else []
    return lines + ["%s for %s in %s" % (", ".join("%s: %s" % (show_who(who, rng), show(e, rng)) for who, e in p[4]), p[1], p[2])
                    for p in pays if p[0] == "for"]


def show_next(t, rng):
    """What follows next for a move or case t that does not end."""
    return "".join("try %s catch " % show(e, rng) for e in t.next[:-1]) + show(t.next[-1], rng) + (" or end" if t.or_end else "")


def write_rules(r, rng):
    """The rules as text, noting the line of each move and clause."""
    lines = ["# random rules"]
    for i, p in enumerate(r["players"]):
        lines.append("players: %s%s" % (p, "  # player %d" % i if rng.random() < 0.3 else ""))
    if r["constants"]:
        lines.append("constants: " + ", ".join(r["constants"]))
    if r["infinitesimals"]:
        lines.append("infinitesimals: " + ", ".join(r["infinitesimals"]))
    for key in ("unknown_constants", "unknown_infinitesimals"):
        if r[key]:
            lines.append("%s: %s" % (key, ", ".join(r[key])))
    lines += ["initial: " + c for c in r["initial"]]
    lines += ["", "start: " + r["start"]]
    r["start_line"] = len(lines)
    if r["state"]:
        lines.append("state: " + ", ".join("%s = %s" % (k, show(v, rng)) for k, v in r["state"].items()))
    for declaration, _ in r["indexed"].values():
        lines.append("state: " + declaration)
    if r["payoff"]:
        lines.append("payoff:" + ("  # at the end" if rng.random() < 0.3 else ""))
        for rule in r["payoff"]:
            pays = show_pays(rule[1], rng)
            if rule[0] is None:
                lines += ["  pay " + p for p in pays]
            else:
                lines.append("  if " + show(rule[0], rng) + (" for %s in %s" % rule[3][:2] if rule[3] else ""))
                rule[2] = len(lines)
                lines += ["    pay " + p for p in pays]
    for m in r["moves"]:
        lines.append("")
        params = "(%s)" % ", ".join("%s: %s" % (name, domain) for name, domain, _ in m.params) if m.params else ""
        lines.append("%smove %s%s by %s%s" % ("honest " if m.honest else "", m.name, params, ", ".join(m.players),
                                          "  # " + m.description if m.description else ""))
        m.line = len(lines)
        m.condition_lines = []
        for c in m.conditions:
            lines.append("  if " + show(c, rng))
            m.condition_lines.append(len(lines))
        m.set_lines = []
        for line in m.sets:
            lines.append("  set " + show_set(line, rng))
            m.set_lines.append(len(lines))
        lines += ["  pay " + p for p in show_pays(m.pays, rng)]
        if m.reveals:
            lines.append("  reveal " + ", ".join(m.reveals))
            m.reveal_line = len(lines)
        when = lambda c: (c.name + ": " if c.name else "") + show(c.when, rng)
        if m.one_line:
            lines.append("  next " + ", ".join("%s when %s" % ("end" if c.end else show_next(c, rng), when(c)) for c in m.cases))
            for c in m.cases:
                c.line = c.next_line = len(lines)
        elif m.cases:
            for c in m.cases:
                lines.append("  when " + when(c) + ("  # " + c.description if c.description else ""))
                c.line = len(lines)
                c.set_lines = []
                for line in c.sets:
                    lines.append("    set " + show_set(line, rng))
                    c.set_lines.append(len(lines))
                lines += ["    pay " + p for p in show_pays(c.pays, rng)]
                lines.append("    end" if c.end else "    next " + show_next(c, rng))
                c.next_line = len(lines)
        else:
            lines.append("  end" if m.end else "  next " + show_next(m, rng))
            m.next_line = len(lines)
    return "\n".join(lines) + "\n"


# ---- playing the rules out, independently of the compiler ----

def condition_value(e, env, point):
    """The truth of a condition after when at `point`: comparisons of payoff expressions, and, or, not, yes, no."""
    kind = e[0]
    if kind == "id":
        return e[1] == "yes"
    if kind == "not":
        return not condition_value(e[1], env, point)
    op = e[1]
    if op in ("and", "or"):
        l, r = condition_value(e[2], env, point), condition_value(e[3], env, point)
        return l and r if op == "and" else l or r
    l, r = amount(e[2], env, point), amount(e[3], env, point)
    return {"=": l == r, "!=": l != r, "<": l < r, "<=": l <= r, ">": l > r, ">=": l >= r}[op]


def play_out(r, point, cpoints):
    """The tree the rules give, as checkmate-convert writes it in JSON (with the truths of each condition at `cpoints`
    for its text), and the honest histories; or Expected."""
    players = r["players"]
    leaves = [0]
    # payoffs are computed at `point`, and at points where one unknown differs, to see which unknowns they use
    points = [point] + [dict(point, **{u: point[u] + Fraction(random.Random(u).randint(1, 999), 7)}) for u in r["unknowns"]]

    # a move for each combination of the values of its parameters, named after them, with the values bound
    moves = []
    for m in r["moves"]:
        for values in itertools.product(*[vs for _, _, vs in m.params]):
            i = copy.copy(m)
            i.bind = {name: v for (name, _, _), (_, v) in zip(m.params, values)}
            i.name = "_".join([m.name] + [text for text, _ in values])
            i.players = [i.bind.get(p, p) for p in m.players]
            moves.append(i)

    def env_of(state, turn):
        env = dict(state)
        env["players"] = players
        env.update({"yes": True, "no": False, "true": True, "false": False, "me": turn})
        env.update({p: p for p in players})
        env.update({p: p for p in ["p0", "p1", "p2"]})
        env.update({n: Amount.symbol(n) for n in r["constants"] + r["infinitesimals"] + r["unknowns"]})
        if len(players) == 2:
            env["other"] = [p for p in players if p != turn][0]
        return env

    def possible_at(turn, state):
        env = env_of(state, turn)
        return [m for m in moves if turn in m.players and
                all(value(c, dict(env, **m.bind), line) for c, line in zip(m.conditions, m.condition_lines))]

    def play(turn, state, payoffs, history, line, honest, revealed):
        """The node, and the honest histories from it (if honest)."""
        possible = possible_at(turn, state)
        if len(history) >= MAX_DEPTH:
            raise Expected("does not end within", line)
        env = env_of(state, turn)
        if not possible:
            raise Expected("none of their moves is possible", line)
        seen = set()
        for m in possible:
            if m.name in seen:
                raise Expected("two moves %s are possible at once" % m.name, m.line)
            seen.add(m.name)
        if honest and not any(m.honest for m in possible):
            raise Expected("but none of their possible moves", line)

        # set and pay lines of a move or a case, all from the state before the move; an amount in the state can only
        # use the unknowns revealed by then
        def update(new_state, line, number, revealed, scope=None):
            at = scope or env
            if line[0] == "for":
                for _, v in line[3]:
                    update(new_state, line[4], number, revealed, dict(at, **{line[1]: v}))
            elif line[0] == "assign":
                for v, e in line[1]:
                    k, x = v if isinstance(v, str) else key(v, at, number), value(e, at, number)
                    if isinstance(x, Amount):
                        values = [x.at(pt) for pt in points]
                        for i, u in enumerate(r["unknowns"]):
                            if u not in revealed and values[i + 1] != values[0]:
                                raise Expected("which is not revealed yet", number)
                    new_state[k] = x
            elif value(line[1], at, number):
                update(new_state, ("assign", line[2]), number, revealed, at)
            elif line[3]:
                update(new_state, line[3], number, revealed, at)

        def pay(new_payoffs, pays):
            pay_at(new_payoffs, pays, env)

        def pay_at(new_payoffs, pays, at):
            for p in pays:
                if p[0] == "for":
                    for _, v in p[3]:
                        pay_at(new_payoffs, p[4], dict(at, **{p[1]: v}))
                    continue
                who, e = p
                i = players.index(at[who] if who in ("me", "other") else who if isinstance(who, str) else value(who, at, 0))
                new_payoffs[i] = [v + amount(e, at, pt) for v, pt in zip(new_payoffs[i], points)]

        children, histories = [], []
        outer = env
        for m in possible:
            # (the parameters of the move are in scope in all its lines)
            env = dict(outer, **m.bind)
            new_state, new_payoffs = dict(state), list(payoffs)
            # (the unknowns that the condition node after the move reveals, which its set lines can use too)
            now = set(revealed) | set(m.reveals)
            for c in m.cases:
                now |= {n for n in names_in(c.when) if n in r["unknowns"]}
            for line, number in zip(m.sets, m.set_lines):
                update(new_state, line, number, now)
            pay(new_payoffs, m.pays)
            on_honest = honest and m.honest

            def follow(t, state, payoffs, line, revealed):
                """What follows move m, or a case t of it: the node, and the honest histories from it."""
                # next try ... catch ...: the first player with a possible move, or else the last one
                nxt = None
                for e in [] if t.end else t.next:
                    nxt = value(e, dict(env_of(state, turn), **m.bind), t.next_line)
                    if possible_at(nxt, state):
                        break
                # next ... or end: the game ends if the next player has no possible move
                if t.end or (t.or_end and not possible_at(nxt, state)):
                    leaves[0] += 1
                    if leaves[0] > MAX_COMPARED:
                        raise TooBig()
                    # payoff:, from the state at the end
                    payoffs = list(payoffs)
                    end = env_of(state, None)
                    for condition, pays, number, spec in r["payoff"]:
                        for at in [dict(end, **{spec[0]: v}) for _, v in spec[2]] if spec else [end]:
                            if condition is None or value(condition, at, number):
                                pay_at(payoffs, pays, at)
                    for values in payoffs:
                        for k, u in enumerate(r["unknowns"]):
                            if u not in revealed and values[k + 1] != values[0]:
                                raise Expected("which is not revealed yet", line)
                    return {"utility": [{"player": p, "value": payoffs[i][0]} for i, p in enumerate(players)]}, [[]]
                return play(nxt, state, payoffs, history + [m.name], line, on_honest, revealed)

            child = {"action": m.name}
            if m.description:
                child["description"] = m.description
            cases = m.cases
            if m.reveals and not cases:
                # reveal without cases: the one condition true
                cases = [Case("", None)]
                cases[0].end, cases[0].next, cases[0].or_end, cases[0].next_line = m.end, m.next, m.or_end, m.next_line
                cases[0].line = m.reveal_line
            if not cases:
                child["child"], below = follow(m, new_state, new_payoffs, m.line, revealed)
                found = [[m.name] + h for h in below]
            else:
                conditions, below = [], []
                for c in cases:
                    case_state, case_payoffs = dict(new_state), list(new_payoffs)
                    for line, number in zip(c.sets, c.set_lines):
                        update(case_state, line, number, now)
                    pay(case_payoffs, c.pays)
                    truth = tuple(c.when is None or condition_value(c.when, env, q) for q in cpoints)
                    node, hs = follow(c, case_state, case_payoffs, c.line, now)
                    condition = {"constraint": truth, "child": node}
                    if c.name:
                        condition["name"] = c.name
                    if c.description:
                        condition["description"] = c.description
                    conditions.append(condition)
                    below.append([{"condition": truth, "path": h} for h in hs])
                child["child"] = {"condition": conditions}
                if m.reveals:
                    child["child"]["reveals"] = list(dict.fromkeys(m.reveals))
                # an honest history continues in every condition: one for each combination of those below them
                combinations = 1
                for b in below:
                    combinations *= len(b)
                if on_honest and combinations > MAX_HISTORIES:
                    raise TooBig()
                found = [[m.name, list(combination)] for combination in itertools.product(*below)] if on_honest else []
            children.append(child)
            if on_honest:
                histories += found
                if len(histories) > MAX_HISTORIES:
                    raise TooBig()
        return {"player": turn, "children": children}, histories

    state = {k: value(e, env_of({}, None), 0) for k, e in r["state"].items()}
    for _, entries in r["indexed"].values():
        state.update({k: value(v[1], env_of({}, None), 0) if isinstance(v, tuple) else v for k, v in entries.items()})
    tree, histories = play(r["start"], state, [[Fraction(0)] * len(points) for _ in players], [], r["start_line"], True,
                           set())
    return tree, histories


def names_in(e):
    if e is None:
        return []
    if e[0] == "id":
        return [e[1]]
    if e[0] in ("neg", "not"):
        return names_in(e[1])
    if e[0] == "num":
        return []
    if e[0] == "idx":
        return [n for a in e[2] for n in names_in(a)]
    if e[0] == "call":
        return names_in(e[2])
    return names_in(e[2]) + names_in(e[3])


def evaluate_payoff(text, point):
    """A payoff as the compiler writes it (numbers, names, + - * / and parentheses), at `point`."""
    if not re.fullmatch(r"[\w.+\-*/ ()]*", text):
        raise Bug("unexpected payoff %r" % text)
    code = re.sub(r"\d+(?:\.\d+)?|[A-Za-z_]\w*",
                  lambda m: "Fraction('%s')" % m.group(0) if m.group(0)[0].isdigit() else "V['%s']" % m.group(0), text)
    return eval(code, {"Fraction": Fraction, "V": point})


def evaluate_condition(text, point):
    """A condition as the compiler writes it (comparisons of payoffs, & | ! and parentheses, true, false), at `point`."""
    if not re.fullmatch(r"[\w.+\-*/ ()<>=!&|]*", text):
        raise Bug("unexpected condition %r" % text)
    code = re.sub(r"\d+(?:\.\d+)?|[A-Za-z_]\w*",
                  lambda m: "Fraction('%s')" % m.group(0) if m.group(0)[0].isdigit() else
                  m.group(0).capitalize() if m.group(0) in ("true", "false") else "V['%s']" % m.group(0), text)
    code = re.sub(r"(?<![<>!=])=(?!=)", "==", code).replace("&", " and ").replace("|", " or ")
    code = re.sub(r"!(?!=)", " not ", code)
    return eval(code, {"Fraction": Fraction, "V": point})


def truths(history, cpoints):
    """An honest history from checkmate-convert, with its conditions replaced by their truths at `cpoints`."""
    if isinstance(history, list):
        return [truths(h, cpoints) for h in history]
    if isinstance(history, dict):
        return {"condition": tuple(evaluate_condition(history["condition"], q) for q in cpoints),
                "path": truths(history["path"], cpoints)}
    return history


def compare(expected, actual, point, cpoints, where="the root"):
    if "condition" in expected:
        if not isinstance(actual.get("condition"), list) or len(actual["condition"]) != len(expected["condition"]):
            raise Bug("at %s: expected a condition node with %d conditions, got %s" % (
                where, len(expected["condition"]), json.dumps(actual)[:200]))
        if actual.get("reveals", []) != expected.get("reveals", []):
            raise Bug("at %s: reveals %s, expected %s" % (where, actual.get("reveals"), expected.get("reveals")))
        for k, (e, a) in enumerate(zip(expected["condition"], actual["condition"])):
            here = "%s, condition %d" % (where, k + 1)
            got = tuple(evaluate_condition(a["constraint"], q) for q in cpoints)
            if got != e["constraint"]:
                raise Bug("at %s: %s is %s at %s, but should be %s" % (here, a["constraint"], got, cpoints, e["constraint"]))
            for key in ("name", "description"):
                if a.get(key) != e.get(key):
                    raise Bug("at %s: %s %r, expected %r" % (here, key, a.get(key), e.get(key)))
            compare(e["child"], a["child"], point, cpoints, here)
        return
    if "utility" in expected:
        if "utility" not in actual:
            raise Bug("at %s: expected a leaf, got %s" % (where, json.dumps(actual)[:200]))
        for e, a in zip(expected["utility"], actual["utility"]):
            if e["player"] != a["player"] or evaluate_payoff(a["value"], point) != e["value"]:
                raise Bug("at %s: the payoff of %s is %s, which is %s, but should be %s" % (
                    where, e["player"], a["value"], evaluate_payoff(a["value"], point), e["value"]))
        if len(expected["utility"]) != len(actual["utility"]):
            raise Bug("at %s: %d payoffs, expected %d" % (where, len(actual["utility"]), len(expected["utility"])))
        return
    if actual.get("player") != expected["player"]:
        raise Bug("at %s: player %s, expected %s" % (where, actual.get("player"), expected["player"]))
    actions = [c["action"] for c in actual.get("children", [])]
    if actions != [c["action"] for c in expected["children"]]:
        raise Bug("at %s: actions %s, expected %s" % (where, actions, [c["action"] for c in expected["children"]]))
    for e, a in zip(expected["children"], actual["children"]):
        if e.get("description") != a.get("description"):
            raise Bug("at %s %s: description %r, expected %r" % (where, e["action"], a.get("description"), e.get("description")))
        compare(e["child"], a["child"], point, cpoints, e["action"] if where == "the root" else where + " " + e["action"])


def mutate(rng, text):
    lines = text.split("\n")
    for _ in range(rng.randint(1, 3)):
        i = rng.randrange(len(lines))
        op = rng.choice(["delete line", "duplicate line", "cut line", "delete char", "insert char"])
        if op == "delete line":
            del lines[i]
        elif op == "duplicate line":
            lines.insert(i, lines[i])
        elif op == "cut line":
            lines[i] = lines[i][:rng.randrange(len(lines[i]) + 1)]
        elif lines[i]:
            j = rng.randrange(len(lines[i]))
            ch = rng.choice(" :,=<>()-+*/#\tabmeyno0189") if op == "insert char" else ""
            lines[i] = lines[i][:j] + ch + lines[i][j + (op == "delete char"):]
        if not lines:
            lines = [""]
    return "\n".join(lines)


def fuzz_one(seed, stats):
    rng = random.Random(seed)
    base = unique_file("rulesTest", "")
    files = [base]
    try:
        r = gen_rules(rng)
        text = write_rules(r, rng)
        src, game, game_json = base + ".rules", base + ".game", base + ".json"
        files += [src, game, game_json]
        with open(src, "w") as f:
            f.write(text)
        symbols = r["constants"] + r["infinitesimals"] + r["unknowns"]
        point = {n: Fraction(rng.choice([-1, 1]) * rng.randint(1, 1000), rng.randint(1, 30)) for n in symbols}
        # conditions are compared at several points with small values, where a small change in them shows
        # (constants are not 0, as amounts can be divided by them)
        cpoints = [{n: Fraction(rng.choice([v for v in range(-8, 9) if v or n not in r["constants"]]), rng.choice([1, 2]))
                    for n in symbols} for _ in range(8)]
        try:
            expected = play_out(r, point, cpoints)
        except Expected as e:
            expected = e
        except TooBig:
            stats["too big"] = stats.get("too big", 0) + 1
            expected = None
        p = run(["node", args.rules, src, game], check_rc=False) if expected is not None else None
        if p is None:
            pass
        elif p.returncode not in (0, 1) or (p.returncode == 1 and not p.stderr.startswith("rules: ")):
            raise Bug("the compiler crashed (%d):\n%s" % (p.returncode, p.stderr[-3000:]))
        elif isinstance(expected, Expected):
            if p.returncode == 0:
                raise Bug("the rules compile, but should give an error at line %d: ...%s..." % (expected.line, expected.message))
            m = re.match(r"rules: [^:]*: line (\d+): (.*)", p.stderr)
            if not m or int(m.group(1)) != expected.line or expected.message not in m.group(2):
                raise Bug("expected an error at line %d: ...%s..., got: %s" % (expected.line, expected.message, p.stderr.strip()))
            stats["errors"] = stats.get("errors", 0) + 1
        else:
            if p.returncode != 0:
                raise Bug("the rules should compile, but: " + p.stderr.strip())
            run([args.convert, game, game_json])
            actual = json.load(open(game_json))
            tree, honest = expected
            compare(tree, actual["tree"], point, cpoints)
            if truths(actual["honest_histories"], cpoints) != honest:
                raise Bug("honest histories %s, expected %s" % (actual["honest_histories"], honest))
            stats["compiled"] = stats.get("compiled", 0) + 1
            if rng.random() < args.analyse:
                try:
                    run([args.checkmate, game], timeout=args.tout)
                    stats["analysed"] = stats.get("analysed", 0) + 1
                except subprocess.TimeoutExpired:
                    stats["analysis timeouts"] = stats.get("analysis timeouts", 0) + 1

        for k in range(3):
            m = base + "-mutated%d.rules" % k
            files.append(m)
            with open(m, "w") as f:
                f.write(mutate(rng, text))
            p = run(["node", args.rules, m], check_rc=False)
            if p.returncode not in (0, 1) or (p.returncode == 1 and not p.stderr.startswith("rules: ")):
                raise Bug("the compiler crashed (%d) on the mutated %s:\n%s" % (p.returncode, m, p.stderr[-3000:]))
            key = "mutants rejected" if p.returncode else "mutants accepted"
            stats[key] = stats.get(key, 0) + 1
    except Bug as e:
        print("=" * 60)
        print("BUG: %s" % e)
        print("files: %s" % " ".join(f for f in files if os.path.exists(f)))
        print("REPRODUCE with: scripts/fuzz_rules.py --seed %d --num 1" % seed)
        print("=" * 60)
        return False
    for f in files:
        if os.path.exists(f):
            os.unlink(f)
    return True


def main():
    global args
    ap = argparse.ArgumentParser()
    ap.add_argument("--seed", type=int, default=None, help="seed of a single iteration")
    ap.add_argument("--num", "-n", type=int, default=None, help="iterations, default: unlimited")
    ap.add_argument("--tout", "-t", type=int, default=20)
    ap.add_argument("--analyse", type=float, default=0.1, help="share of compiled games that checkmate analyses")
    ap.add_argument("--rules", default=os.path.join(SCRIPTS, "rules.mjs"))
    ap.add_argument("--checkmate", default="build/checkmate")
    ap.add_argument("--convert", default="build/checkmate-convert")
    args = ap.parse_args()
    os.makedirs("out", exist_ok=True)
    stats = {}
    i = 0
    while args.num is None or i < args.num:
        i += 1
        seed = args.seed if args.seed is not None else random.SystemRandom().randrange(2**63)
        ok = fuzz_one(seed, stats)
        if not ok or i % 50 == 0 or i == args.num:
            print("after %d iterations: %s" % (i, ", ".join("%s %d" % kv for kv in sorted(stats.items()))))
        if not ok:
            sys.exit(1)
    print("Done: %d iterations, no bugs" % i)


if __name__ == "__main__":
    main()
