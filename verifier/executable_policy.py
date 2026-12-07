"""Executable-source restrictions supplement the exact Lean audit and OS isolation.

This lexical check is defense in depth; it is not a replacement for either.
"""
from pathlib import Path
import re


CHAR_LITERAL = re.compile(r"""'(?:[^\\]|\\(?:[\\'"rnt]|x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}))'""")
RAW_STRING = re.compile(r'r(#*)"')
# Include Lean's letter-like and subscript ranges (Init/Meta/Defs.lean).
# Consume names as units: a prime or a final `r` is not a new literal token.
IDENT_EXTRA = r"\u0370-\u03ff\u1d62-\u1d6a\u1f00-\u1ffe\u2080-\u209c\u2100-\u214f\u2c7c\U0001d49c-\U0001d59f"
IDENTIFIER = re.compile(rf"(?:[^\W\d]|[{IDENT_EXTRA}])(?:[\w'.!?]|[{IDENT_EXTRA}])*")


def strip_lean(src: str) -> str:
    """Mask comments and literals without hiding adjacent code.

    This is deliberately a restricted lexical policy, not a Lean parser.
    Interpolated strings contain executable terms, so reject them instead of
    treating their contents as inert text. Keep quoted identifiers visible.
    """
    out = []
    i, n, depth = 0, len(src), 0
    previous = ""

    def mask(value: str) -> str:
        return "".join("\n" if ch == "\n" else " " for ch in value)

    while i < n:
        c = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if depth > 0:
            if c == "/" and nxt == "-":
                depth += 1
                i += 2
                out.append("  ")
                continue
            if c == "-" and nxt == "/":
                depth -= 1
                i += 2
                out.append("  ")
                continue
            out.append("\n" if c == "\n" else " ")
            i += 1
            continue
        if c == "/" and nxt == "-":
            depth = 1
            i += 2
            out.append("  ")
            continue
        if c == "-" and nxt == "-":
            j = src.find("\n", i)
            j = n if j < 0 else j
            out.append(" " * (j - i))
            i = j
            continue
        if c == "«":
            j = src.find("»", i + 1)
            if j < 0:
                raise ValueError("unterminated quoted identifier")
            out.append(src[i:j + 1])
            i, previous = j + 1, "»"
            continue
        if c == "'":
            literal = CHAR_LITERAL.match(src, i)
            if literal:
                out.append(mask(literal[0]))
                i, previous = literal.end(), "'"
                continue
        raw = RAW_STRING.match(src, i) if c == "r" and (i == 0 or src[i - 1] != ".") else None
        if raw:
            end = '"' + raw[1]
            j = src.find(end, raw.end())
            if j < 0:
                raise ValueError("unterminated raw string literal")
            j += len(end)
            out.append(mask(src[i:j]))
            i, previous = j, '"'
            continue
        if c == '"':
            if previous == "!":
                raise ValueError("interpolated strings are outside the executable subset")
            j = i + 1
            while j < n and src[j] != '"':
                if src[j] == "\\":
                    j += 1
                j += 1
            if j >= n:
                raise ValueError("unterminated string literal")
            j += 1
            out.append(mask(src[i:j]))
            i, previous = j, '"'
            continue
        identifier = IDENTIFIER.match(src, i)
        if identifier:
            out.append(identifier[0])
            i, previous = identifier.end(), identifier[0][-1]
            continue
        out.append(c)
        if not c.isspace():
            previous = c
        i += 1
    if depth:
        raise ValueError("unterminated block comment")
    return "".join(out)


ROOTS = {"Consensus", "ConsensusCandidate", "Mathlib", "Batteries", "Std", "Init"}
OMEGA_IMPORT = re.compile(r"\bimport\s+Lean\.Elab\.Tactic\.Omega\b")
# Words that give candidate source a way to run code while it is compiled, or to
# replace what is compiled. Besides the declarations of syntax and elaborators:
# the `simproc` family runs when `simp` uses it and `by_elab`, `run_meta`, `run_conv`
# and `eval%` run at once; `binder_predicate` is `syntax` with `macro_rules` under another name;
# `set_library_suggestions` and `add_aesop_rules` register a term or a declaration
# that a tactic evaluates and calls later; every `builtin_` command registers code
# inside generated source, where the attribute check below cannot see it; `verso`
# and `docs_to_verso` turn documentation comments, which are masked here, into text
# that Lean elaborates; `idbg` makes the compiled program evaluate what a local peer
# sends; `include_str` reads a file of the build host; every name of the `Lean` and
# `Qq` namespaces, of `IO` and of the elaboration monads is out, because nothing a
# protocol or its proof needs lives there. The one permitted `Lean` import is
# removed before the search.
FORBIDDEN = re.compile(
    r"\b(?:sorry|admit|axiom|partial|opaque|native_decide|implemented_by|extern|csimp|"
    r"initialize|run_tac|run_cmd|run_elab|run_io|run_meta|run_conv|run_tacq|elab|elab_rules|by_elab|by_elabq|macro|"
    r"macro_rules|syntax|declare_syntax_cat|binder_predicate|prelude|module|skipKernelTC|"
    r"(?:cbv_|d)?simproc(?:_decl|_pattern)?|grind_propagator|set_library_suggestions|add_aesop_rules|"
    r"include_str|idbg|verso|docs_to_verso|"
    r"Lean|Qq|(?:Base|E)?IO|(?:Meta|Tactic|Core|TermElab|CommandElab|Macro|Simp|Delab|Unexpand|Frontend)M)\b|"
    r"\bunsafe\w*|\bbuiltin_\w+|\beval%|"
    r"#[A-Za-z_]",
    re.M)
# Options whose value names a program that a tactic starts or a file that a tactic
# writes, or that make the compiler start a server, with every option below them.
FORBIDDEN_OPTIONS = ("sat.solver", "aesop.stats.file", "trace.profiler.serve", "trace.profiler.output")
# Options that bound the work of one command, with the largest value a submission may
# set (Lean's default in the comment). The value must be a decimal literal from 1 to
# the cap: `0` means no limit to Lean. Heartbeats bound elaboration and the kernel
# check of each declaration the same way on every machine; the wall-clock budgets of
# the proof stage bound the whole build. The maintained baseline sets
# `maxHeartbeats 2000000`.
COST_CAPS = {
    "maxHeartbeats": 4_000_000,                # 200,000
    "synthInstance.maxHeartbeats": 4_000_000,  # 20,000
    "maxRecDepth": 2_048,                      # 512
    "synthInstance.maxSize": 512,              # 128
    "maxSynthPendingDepth": 4,                 # 1
    "exponentiation.threshold": 1_024,         # 256
}
# `set_option` and the parts of an option name: an identifier or a name in `«»`.
SET_OPTION = re.compile(r"\bset_option\b\s*")
NAME_PART = re.compile(r"«[^»]*»|[^\W\d][\w'!?]*")
OPTION_VALUE = re.compile(r"\s*([^\s()\[\]{},]*)")
# Attributes are an allowlist. An attribute can register code that the elaborator,
# the simplifier or the pretty-printer runs later (`delab`, `app_unexpander`,
# `norm_num`, `positivity`, `command_elab`, `init`, ...), and new ones appear with
# every dependency update, so the ones that only tag a declaration are listed.
# `aesop` is not among them: without a builder, or with the builder `tactic`, it
# evaluates the tagged declaration and runs it as a tactic.
ATTRIBUTES = {
    "simp", "simps", "reducible", "semireducible", "irreducible", "instance_reducible", "implicit_reducible",
    "inline", "noinline", "always_inline", "specialize", "nospecialize",
    "elab_as_elim", "induction_eliminator", "cases_eliminator", "match_pattern", "coe",
    "ext", "congr", "gcongr", "refl", "symm", "trans", "mono", "norm_cast", "push_cast", "fun_prop",
    "instance", "default_instance", "class", "deprecated", "nolint", "inherit_doc",
    "to_additive", "grind", "pp_nodot", "pp_using_anonymous_constructor",
}
ATTRIBUTE_OPEN = re.compile(r"@\[|\battribute\s*\[")
ATTRIBUTE_NAME = re.compile(r"(?:-\s*)?(?:(?:local|scoped)\s+)?([A-Za-z_][A-Za-z0-9_.!?']*)")
# `simps` and `to_additive` pass the attributes of `(attr := ...)` on to the
# declarations they generate; that list would need the same check, so it is refused.
NESTED_ATTRIBUTES = re.compile(r"\battr\s*:=")
CLOSING = {"(": ")", "[": "]", "{": "}"}
# Options of `linarith` and `nlinarith` that are compiled and run as code, not read as data.
LINARITH = re.compile(r"\bn?linarith\b(?:\s*[!?])*")
LINARITH_CODE = {"config", "oracle", "preprocessors"}
# Every tactic of the pinned dependencies that takes Aesop clauses (`Aesop.tactic_clause`):
# Aesop's own and Mathlib's tactics built on it. `(add ...)` registers a rule like the
# attribute. verifier/tests/test_policy.py compares this list with the dependencies.
AESOP_TACTICS = (
    "aesop", "aesop?", "aesop_cat", "aesop_cat?", "aesop_cat_nonterminal", "aesop_mat",
    "aesop_graph", "aesop_graph?", "aesop_graph_nonterminal", "finiteness", "finiteness?",
    "finiteness_nonterminal", "restrict_tac", "restrict_tac?", "arith_mult", "arith_mult?",
)
# A keyword counts only where Lean reads it as a whole token: a letter, digit, `_`, `'`,
# `!` or `?` on either side, a `.` before it, or a `.` and a name after it make it part of
# an identifier, as in `aesopology`, `finitenessLemma`, `aesop'` or `Foo.aesop`. A `?`
# after a space is taken with the name, which only errs towards rejecting.
TOKEN_START = r"(?<![\w'!?.])"
TOKEN_END = r"(?![\w'!?]|\.[^\W\d])"
AESOP = re.compile(
    TOKEN_START + "(?:" + "|".join(re.escape(name) for name in sorted(AESOP_TACTICS, key=len, reverse=True))
    + ")" + TOKEN_END + r"(?:\s+\?" + TOKEN_END + ")?")
# Commands that lift the limits of the options in COST_CAPS: Lean's `unlock_limits` sets
# `maxHeartbeats`, `maxRecDepth` and `synthInstance.maxHeartbeats` to 0 for what follows,
# and Mathlib's `guard_min_heartbeats ... in` elaborates the command it wraps under
# `maxHeartbeats 0` (its number is a threshold of the measurement, not a limit).
UNLIMITING = re.compile(TOKEN_START + "(?:unlock_limits|guard_min_heartbeats)" + TOKEN_END)
OPTION_FLAG = re.compile(r"\s*[+-]\s*[A-Za-z_][\w.']*")
CLAUSE = re.compile(r"\s*\(\s*([A-Za-z_]\w*)")


def unquoted(text: str) -> str:
    """The text with the marks of quoted identifiers removed."""
    return text.replace("«", "").replace("»", "")


def split_brackets(text: str, start: int) -> tuple[list[str], int] | None:
    """The comma-separated parts between the bracket before `start` and its partner.

    Returns the parts and the position after the closing bracket, or None when the
    brackets do not nest properly. Quoted identifiers are skipped as units.
    """
    parts, stack, begin, i = [], [CLOSING[text[start - 1]]], start, start
    while i < len(text):
        c = text[i]
        if c == "«":
            i = text.find("»", i)
            if i < 0:
                return None
        elif c in CLOSING:
            stack.append(CLOSING[c])
        elif c in ")]}":
            if stack.pop() != c:
                return None
            if not stack:
                return parts + [text[begin:i]], i + 1
        elif c == "," and len(stack) == 1:
            parts.append(text[begin:i])
            begin = i + 1
        i += 1
    return None


def attributes_allowed(text: str) -> bool:
    """Whether every attribute applied or erased in `text` is on the allowlist."""
    for match in ATTRIBUTE_OPEN.finditer(text):
        items = split_brackets(text, match.end())
        if items is None:
            # A list that is never closed could hide its content from this scan.
            return False
        for item in items[0]:
            name = ATTRIBUTE_NAME.match(item.strip())
            if not name or name[1] not in ATTRIBUTES or NESTED_ATTRIBUTES.search(unquoted(item)):
                return False
    return True


def clauses(text: str, position: int) -> list[str] | None:
    """First words of the parenthesised clauses that follow a tactic name directly."""
    words = []
    while True:
        flag = OPTION_FLAG.match(text, position)
        if flag:
            position = flag.end()
            continue
        clause = CLAUSE.match(text, position)
        if not clause:
            return words
        inside = split_brackets(text, text.index("(", position) + 1)
        if inside is None:
            return None
        words.append(clause[1])
        position = inside[1]


def tactic_options_allowed(text: str) -> bool:
    """Whether no tactic call hands candidate code to the tactic as an option."""
    for pattern, refused in ((LINARITH, LINARITH_CODE), (AESOP, {"add"})):
        for match in pattern.finditer(text):
            words = clauses(text, match.end())
            if words is None or refused.intersection(words):
                return False
    return True


def set_options(text: str) -> list[tuple[str, str]]:
    """The name and the value of every `set_option`, read as Lean reads them.

    A name is a dotted sequence of parts, each an identifier or a name in `«»`, and it
    ends with its last part: `set_option «maxHeartbeats»0` sets `maxHeartbeats` to `0`.
    The marks of quoted parts are dropped, so a quoted spelling names the same option.
    The value is what follows up to a space or a bracket.
    """
    options = []
    for match in SET_OPTION.finditer(text):
        position, parts = match.end(), []
        while part := NAME_PART.match(text, position):
            parts.append(part[0][1:-1] if part[0].startswith("«") else part[0])
            position = part.end()
            if not (text.startswith(".", position) and NAME_PART.match(text, position + 1)):
                break
            position += 1
        options.append((".".join(parts), OPTION_VALUE.match(text, position)[1]))
    return options


def option_names_allowed(text: str) -> bool:
    """Whether no `set_option` names a forbidden option or an option below one."""
    return not any(name == forbidden or name.startswith(forbidden + ".")
                   for name, _ in set_options(text) for forbidden in FORBIDDEN_OPTIONS)


def cost_options_allowed(text: str) -> bool:
    """Whether every option that bounds the work of a command stays within its cap, and
    no command lifts those limits."""
    if UNLIMITING.search(text):
        return False
    for name, value in set_options(text):
        cap = COST_CAPS.get(name)
        if cap is not None and not (re.fullmatch(r"[1-9][0-9]*", value) and int(value) <= cap):
            return False
    return True


def broken_rules(text: str) -> list[str]:
    """Names of the rules that masked source text breaks; empty when it is accepted."""
    rules = []
    if FORBIDDEN.search(OMEGA_IMPORT.sub("", text)):
        rules.append("word")
    # Option names are read with their parts in `«»`, which end where Lean ends them.
    if not option_names_allowed(text):
        rules.append("option")
    if not cost_options_allowed(text):
        rules.append("cost option")
    if not attributes_allowed(text):
        rules.append("attribute")
    # Clause names are compared without `«»`: a quoted spelling can name the same thing.
    if not tactic_options_allowed(unquoted(text)):
        rules.append("tactic option")
    return rules


def check(submission: Path) -> list[str]:
    problems = []
    for path in sorted(submission.rglob("*.lean")):
        name = path.relative_to(submission)
        try:
            text = strip_lean(path.read_text())
        except ValueError as error:
            problems.append(f"{name}: {error}")
            continue
        if broken_rules(text):
            problems.append(f"{name}: forbidden executable/metaprogramming construct")
        # Lean allows whitespace/newlines between `import` and its module.
        for match in re.finditer(r"\bimport\s+(\S+)", text):
            mod = match[1]
            if mod.split(".")[0] not in ROOTS and mod != "Lean.Elab.Tactic.Omega":
                problems.append(f"{name}: import outside the permitted module roots")
    return problems
