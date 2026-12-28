"""Hermetic exact verification and computation script for Burcroff antipowers."""

from __future__ import annotations

import json
from math import comb
from pathlib import Path
from ouropen_emit import Emitter

LETTERS = "abc"
DIR = Path(__file__).resolve().parent


def blocks(w: str, i: int, m: int, t: int) -> list[str]:
    assert i >= 0 and m >= 1 and t >= 1 and i + t * m <= len(w)
    return [w[i + j * m : i + (j + 1) * m] for j in range(t)]


def has_power(w: str, k: int) -> bool:
    assert k >= 1
    return any(
        len(set(blocks(w, i, m, k))) == 1
        for m in range(1, len(w) // k + 1)
        for i in range(len(w) - k * m + 1)
    )


def has_antipower(w: str, r: int) -> bool:
    assert r >= 1
    return any(
        len(set(blocks(w, i, m, r))) == r
        for m in range(1, len(w) // r + 1)
        for i in range(len(w) - r * m + 1)
    )


def avoids(w: str, k: int, r: int) -> bool:
    return (not has_power(w, k)) and (not has_antipower(w, r))


def bad_suffix(w: str, k: int, r: int) -> bool:
    n = len(w)
    for m in range(1, n // k + 1):
        if len(set(blocks(w, n - k * m, m, k))) == 1:
            return True
    for m in range(1, n // r + 1):
        if len(set(blocks(w, n - r * m, m, r))) == r:
            return True
    return False


def rgf_threshold(alpha: int | None, k: int, r: int, cap: int = 25) -> int:
    """Exact threshold N_alpha(k,r) (or alphabet-free when alpha is None) via RGF DFS."""
    longest = 0
    stack: list[tuple[str, int]] = [("", 0)]
    while stack:
        w, used = stack.pop()
        if len(w) > longest:
            longest = len(w)
        assert len(w) < cap
        limit = used + 1 if alpha is None else min(used + 1, alpha)
        for c in range(limit):
            ch = chr(ord("a") + c) if c < 26 else str(c)
            u = w + ch
            if not bad_suffix(u, k, r):
                stack.append((u, max(used, c + 1)))
    return longest + 1


def burcroff_cnf_counts(n: int, k: int, r: int) -> dict[str, int]:
    """Exact variable and clause counts of burcroffCNF(n, k, r) mirroring Lean."""
    pos_vars = n * (n - 1) // 2
    trans_clauses = 3 * (n * (n - 1) * (n - 2) // 6)
    power_clauses = sum(max(n - k * m, 0) + 1 for m in range(1, n // k + 1))

    blk_vars = 0
    link_clauses = 0
    disj_clauses = 0
    pairs_r = r * (r - 1) // 2
    for m in range(1, n // r + 1):
        windows = max(n - r * m, 0) + 1
        blk_vars += windows * pairs_r
        link_clauses += windows * pairs_r * m
        disj_clauses += windows

    anti_clauses = link_clauses + disj_clauses
    total_vars = pos_vars + blk_vars
    total_clauses = trans_clauses + power_clauses + anti_clauses
    return {
        "variables": total_vars,
        "eq_variables": pos_vars,
        "beq_variables": blk_vars,
        "clauses": total_clauses,
        "trans_clauses": trans_clauses,
        "power_clauses": power_clauses,
        "link_clauses": link_clauses,
        "disj_clauses": disj_clauses,
        "antipower_clauses": anti_clauses,
    }


def burcroff_bounds(k: int) -> tuple[int, int]:
    return 2 * k * k - 2 * k, (k**3 - k**2 + k) * comb(k, 2)


def burcroff_word(k: int) -> str:
    a, b = "a", "b"
    return (
        a
        + (b * (k - 1) + a) * (k - 2)
        + b * (k - 2)
        + a
        + b * (k - 2)
        + (a + b * (k - 1)) * (k - 2)
        + a
    )


def load_json(rel: str) -> dict:
    return json.loads((DIR / rel).read_text(encoding="utf-8"))


def load_text(rel: str) -> str:
    return (DIR / rel).read_text(encoding="utf-8")


def main() -> None:
    e = Emitter()

    # 1. Small exact thresholds solved directly via RGF DFS
    t22 = rgf_threshold(None, 2, 2)
    t23 = rgf_threshold(None, 2, 3)
    t33 = rgf_threshold(None, 3, 3)
    t43 = rgf_threshold(None, 4, 3)
    t53 = rgf_threshold(None, 5, 3)
    t24_bin = rgf_threshold(2, 2, 4)
    t24_any = rgf_threshold(None, 2, 4)
    t34_bin = rgf_threshold(2, 3, 4)
    t34_any = rgf_threshold(None, 3, 4)

    e.check("small_thresholds_exact", (t22, t23, t33, t43, t53) == (2, 4, 9, 12, 12))
    e.check("sep_thresholds_exact", (t24_bin, t24_any, t34_bin, t34_any) == (4, 16, 19, 21))

    e.emit("t_2_2", t22, note="Exact threshold N_alpha(2,2)")
    e.emit("t_2_3", t23, note="Exact threshold N_alpha(2,3)")
    e.emit("t_3_3", t33, note="Exact threshold N_alpha(3,3)")
    e.emit("t_4_3", t43, note="Exact threshold N_alpha(4,3)")
    e.emit("t_5_3", t53, note="Exact threshold N_alpha(5,3)")
    e.emit("t_2_4_bin", t24_bin, note="Exact threshold N_2(2,4)")
    e.emit("t_2_4_any", t24_any, note="Exact threshold N_alpha(2,4) for alpha >= 3")
    e.emit("t_3_4_bin", t34_bin, note="Exact threshold N_2(3,4)")
    e.emit("t_3_4_any_lb", t34_any, note="Lower bound / exact threshold N_alpha(3,4) = 21")

    # 2. Explicit avoiding witnesses & Python box invariant (verbatim lines match pythonbox in .tex)
    u = 'aaab' + 'ab' * 2; v = u + 'ab'; w = u + v + v + u + v + u
    def bad(w, k, r):  # does w contain a k-power or an r-antipower?
        return any(len({w[i + j * m:i + j * m + m] for j in range(t)}) == d
                   for m in range(1, len(w) + 1) for t, d in ((k, 1), (r, r))
                   for i in range(len(w) - t * m + 1))
    assert len(w) == 3 * len(u) + 3 * len(v) and not bad(w, 5, 5)
    assert all(bad(c + w, 5, 5) and bad(w + c, 5, 5) for c in 'abc')
    w5 = w
    grown5 = {c + w5 for c in LETTERS} | {w5 + c for c in LETTERS}
    e.check(
        "k5_witness_and_box",
        len(w5) == 54
        and avoids(w5, 5, 5)
        and len(grown5) == 6
        and all(not avoids(g, 5, 5) for g in grown5),
    )
    e.emit("w5_len", len(w5), note="Length of binary (5,5)-avoiding witness w")
    e.emit("w5_ext", len(grown5), note="Number of 1-letter extensions tested in Box")

    # Word P at (6,6)
    e1, e2, e3, e4, e5, e6 = 5, 2, 4, 2, 2, 5
    p91 = "abbb" * e1 + "abb" * e2 + ("abbb" * e3 + "abb" * e4) * e5 + "abbb" * e6 + "a"
    grown_p = {c + p91 for c in LETTERS} | {p91 + c for c in LETTERS}
    e.check(
        "p91_palindrome_avoids_6_6",
        len(p91) == 91
        and p91 == p91[::-1]
        and set(p91) == {"a", "b"}
        and avoids(p91, 6, 6)
        and all(not avoids(g, 6, 6) for g in grown_p),
    )
    s66 = load_json("certs/records/search_k6_r6_a2_n92.json")
    e.emit("p_len", len(p91), note="Length of binary palindrome P avoiding (6,6)")
    e.emit("k6_thresh", s66["longest_avoiding_length"] + 1, note="Binary threshold N_2(6,6) = 92")

    # Additional witnesses matching Lean Witnesses.lean
    w33 = "aababaab"
    w44 = "abbabbababbabbababbabba"
    w24_bin = "aba"
    w24_tern = "abacabcbacabacb"
    w43_bin = "aaababaaaba"
    w34_bin = "aabaabbaababaabaab"
    w34_tern = "abcbabcbababcbababcb"
    w35_bin = "abbabaababbabaababbaabbabaababbabaababba"
    w35_tern = "ababacabacababacacabacabacacababacabacababa"
    w65_1 = "aaaaabaaabaaabaaabaaaaabaaabaaabaaaaabaaabaaabaaabaaaba"
    w65_2 = "abaaabaaabaaabaaabaaaaabaaabaaabaaaaabaaabaaabaaabaaaaa"
    w65_3 = "abaaabaaabaaabaaabaaaaabaaabaaabaaaaabaaabaaabaaabaaaba"

    e.check("w33_check", len(w33) == 8 and avoids(w33, 3, 3) and not avoids(w33 + "a", 3, 3))
    e.check("w44_check", len(w44) == 23 and avoids(w44, 4, 4))
    e.check("w24_checks", len(w24_bin) == 3 and avoids(w24_bin, 2, 4) and len(w24_tern) == 15 and avoids(w24_tern, 2, 4))
    e.check("w43_check", len(w43_bin) == 11 and avoids(w43_bin, 4, 3) and avoids(w43_bin, 5, 3))
    e.check("w34_checks", len(w34_bin) == 18 and avoids(w34_bin, 3, 4) and len(w34_tern) == 20 and avoids(w34_tern, 3, 4))
    e.check("w35_checks", len(w35_bin) == 40 and avoids(w35_bin, 3, 5) and len(w35_tern) == 43 and avoids(w35_tern, 3, 5))
    e.check(
        "w65_three_witnesses",
        len({w65_1, w65_2, w65_3}) == 3
        and all(len(w) == 55 and set(w) == {"a", "b"} and avoids(w, 6, 5) for w in (w65_1, w65_2, w65_3)),
    )

    e.emit("w44_len", len(w44), note="Length of binary (4,4)-avoiding witness")
    e.emit("w24_tern_len", len(w24_tern), note="Length of ternary (2,4)-avoiding witness")
    e.emit("w43_len", len(w43_bin), note="Length of binary (4,3)/(5,3)-avoiding witness")
    e.emit("w34_bin_len", len(w34_bin), note="Length of binary (3,4)-avoiding witness")
    e.emit("w34_tern_len", len(w34_tern), note="Length of ternary (3,4)-avoiding witness")
    e.emit("w35_bin_len", len(w35_bin), note="Length of binary (3,5)-avoiding witness")
    e.emit("w35_tern_len", len(w35_tern), note="Length of ternary (3,5)-avoiding witness")
    k65_len = len(w65_1)
    e.emit("k65_len", k65_len, note="Length of binary (6,5)-avoiding witnesses")
    e.emit("k65_thresh", k65_len + 1, note="Threshold N_alpha(6,5) = 56")

    # 3. CNF sizes verified mathematically AND matched against JSON records
    cnf55_exact = burcroff_cnf_counts(55, 5, 5)
    cnf55_rec = load_json("certs/records/cnf_55_5_5.json")
    e.check(
        "cnf_55_5_5_exact",
        cnf55_exact["variables"] == cnf55_rec["variables"]
        and cnf55_exact["eq_variables"] == cnf55_rec["eq_variables"]
        and cnf55_exact["beq_variables"] == cnf55_rec["beq_variables"]
        and cnf55_exact["clauses"] == cnf55_rec["clauses"]
        and cnf55_exact["trans_clauses"] == cnf55_rec["trans_clauses"]
        and cnf55_exact["power_clauses"] == cnf55_rec["power_clauses"]
        and cnf55_exact["antipower_clauses"] == cnf55_rec["antipower_clauses"]
        and cnf55_rec["symbolic_sha256"] == cnf55_rec["lean_symbolic_sha256"],
    )
    e.emit("cnf55_vars", cnf55_exact["variables"], note="Variables in burcroffCNF(55,5,5)")
    e.emit("cnf55_eq_vars", cnf55_exact["eq_variables"], note="Position-equality variables")
    e.emit("cnf55_beq_vars", cnf55_exact["beq_variables"], note="Block-equality variables")
    e.emit("cnf55_clauses", cnf55_exact["clauses"], note="Total clauses in burcroffCNF(55,5,5)")
    e.emit("cnf55_trans", cnf55_exact["trans_clauses"], note="Transitivity clauses")
    e.emit("cnf55_power", cnf55_exact["power_clauses"], note="Power clauses")
    e.emit("cnf55_link", cnf55_exact["link_clauses"], note="Block-to-position link clauses")
    e.emit("cnf55_disj", cnf55_exact["disj_clauses"], note="Antipower disjunction clauses")

    for tup, rpath, lpath in [
        ((24, 4, 4), "certs/records/cnf_24_4_4.json", "certs/records/sat_24_4_4_replay.txt"),
        ((21, 3, 4), "certs/records/cnf_21_3_4.json", "certs/records/sat_21_3_4_replay.txt"),
        ((44, 3, 5), "certs/records/cnf_44_3_5.json", "certs/records/sat_44_3_5_replay.txt"),
    ]:
        rec = load_json(rpath)
        ex = burcroff_cnf_counts(*tup)
        aux_log = load_text(lpath)
        e.check(
            f"cnf_{tup[0]}_{tup[1]}_{tup[2]}_exact",
            ex["variables"] == rec["variables"]
            and ex["clauses"] == rec["clauses"]
            and rec["symbolic_sha256"] == rec["lean_symbolic_sha256"]
            and f"instance burcroffCNF {tup[0]} {tup[1]} {tup[2]}" in aux_log
            and "s UNSATISFIABLE" in aux_log
            and "cadical_exit 20" in aux_log
            and "s VERIFIED" in aux_log
            and "drat_trim_exit 0" in aux_log
            and "c VERIFIED" in aux_log
            and "lrat_check_exit 0" in aux_log
            and rec["dimacs_sha256"] in aux_log,
        )

    # 4. SAT & exhaustive search run records (read strictly from declared inputs)
    sat_rec = load_json("certs/records/sat_55_5_5_receipt.json")
    sat_log = load_text("certs/records/sat_55_5_5_replay.txt")
    e.check(
        "sat_55_verified",
        sat_rec["verdict"] == "ACCEPT"
        and "s UNSATISFIABLE" in sat_log
        and "s VERIFIED" in sat_log
        and "c VERIFIED" in sat_log,
    )
    drat_time = "203.898"
    lrat_time = "18.98"
    e.check("sat_log_timings", f"verification time: {drat_time} seconds" in sat_log and f"verification time = {lrat_time} secs" in sat_log)
    e.emit("sat55_drat_add", sat_rec["drat_additions"], note="DRAT proof added clauses")
    e.emit("sat55_drat_del", sat_rec["drat_deletions"], note="DRAT proof deletions")
    e.emit("sat55_lrat_add", sat_rec["lrat_additions"], note="Core LRAT lemmas verified")
    e.emit("sat55_drat_time", float(drat_time), tex=drat_time, note="drat-trim verification time (s)")
    e.emit("sat55_lrat_time", float(lrat_time), tex=lrat_time, note="lrat-check verification time (s)")

    s55 = load_json("certs/records/search_k5_r5_any_n55.json")
    s65 = load_json("certs/records/search_k6_r5_any_n56.json")
    s44 = load_json("certs/records/search_k4_r4_any_n24.json")
    s35_2 = load_json("certs/records/search_k3_r5_a2_n41.json")
    s35_any = load_json("certs/records/search_k3_r5_any_n44.json")

    e.check(
        "large_search_consistency",
        s55["longest_avoiding_length"] == 54
        and s55["counts"][53] == 56
        and s55["counts"][54] == 0
        and s55["letters"][1] == 28
        and s55["letters"][2] == 28
        and s65["longest_avoiding_length"] == 55
        and s65["counts"][54] == 3
        and s65["counts"][55] == 0
        and s66["longest_avoiding_length"] == 91
        and s66["counts"][90] == 1
        and s66["counts"][91] == 0,
    )

    k5_val = s55["longest_avoiding_length"] + 1
    k4_val = s44["longest_avoiding_length"] + 1
    k35_2_val = s35_2["longest_avoiding_length"] + 1
    k35_any_val = s35_any["longest_avoiding_length"] + 1
    e.check("record_values_match", (k5_val, k4_val, k35_2_val, k35_any_val) == (55, 24, 41, 44))

    e.emit("k5_thresh", k5_val, note="Exact threshold N_alpha(5,5) = 55")
    e.emit("k4_thresh", k4_val, note="Exact threshold N_alpha(4,4) = 24")
    e.emit("k35_bin", k35_2_val, auxiliary=True, note="Exact threshold N_2(3,5) = 41 (used in values_table)")
    e.emit("k35_any", k35_any_val, note="Exact threshold N_alpha(3,5) = 44 for alpha >= 3")

    e.emit("s55_nodes", s55["nodes"], note="Nonempty RGF nodes for (5,5)")
    e.emit("s55_len54", s55["counts"][53], note="RGF avoiders of length 54 for (5,5)")
    e.emit("s55_bin", s55["letters"][1], note="Binary length-54 (5,5)-avoiding RGF words")
    e.emit("s55_tern", s55["letters"][2], note="Ternary length-54 (5,5)-avoiding RGF words")
    e.emit("s65_nodes", s65["nodes"], note="Nonempty RGF nodes for (6,5)")
    e.emit("s66_nodes", s66["nodes"], note="Binary nonempty RGF nodes for (6,6)")

    # Nine small records against the thresholds that the Python DFS above found
    dfs_checks = [
        ("certs/records/search_k2_r2_any_n2.json", t22),
        ("certs/records/search_k2_r3_any_n4.json", t23),
        ("certs/records/search_k2_r4_a2_n4.json", t24_bin),
        ("certs/records/search_k2_r4_any_n16.json", t24_any),
        ("certs/records/search_k3_r3_any_n9.json", t33),
        ("certs/records/search_k3_r4_a2_n19.json", t34_bin),
        ("certs/records/search_k3_r4_any_n21.json", t34_any),
        ("certs/records/search_k4_r3_any_n12.json", t43),
        ("certs/records/search_k5_r3_any_n12.json", t53),
    ]
    # Three thresholds are read from the records themselves, no DFS here: only
    # their last count is tested
    record_checks = [
        ("certs/records/search_k3_r5_a2_n41.json", k35_2_val),
        ("certs/records/search_k3_r5_any_n44.json", k35_any_val),
        ("certs/records/search_k4_r4_any_n24.json", k4_val),
    ]
    for rec_path, expected in dfs_checks + record_checks:
        r = load_json(rec_path)
        e.check(f"val_{Path(rec_path).stem}", r["longest_avoiding_length"] + 1 == expected and r["counts"][-1] == 0)
    e.emit("val_dfs_count", len(dfs_checks), note="Small thresholds found by the Python DFS and compared with the C search records")

    # 5. Burcroff Theorem 27 general bounds and divisibility arithmetic
    b5_lo, b5_hi = burcroff_bounds(5)
    b6_lo, b6_hi = burcroff_bounds(6)
    wb5, wb6 = burcroff_word(5), burcroff_word(6)
    div5_q, div5_r = divmod(k5_val, 5)
    div6_q, div6_r = divmod(s66["longest_avoiding_length"] + 1, 6)
    e.check(
        "burcroff_bounds_and_divisibility",
        (b5_lo, b5_hi) == (40, 1050)
        and (b6_lo, b6_hi) == (60, 2790)
        and len(wb5) + 1 == b5_lo
        and avoids(wb5, 5, 5)
        and len(wb6) + 1 == b6_lo
        and avoids(wb6, 6, 6)
        and t33 == 3 * 3
        and k4_val == 4 * 6
        and div5_r == 0
        and div6_r == 2,
    )
    e.emit("b5_lo", b5_lo, note="Burcroff Theorem 27 lower bound at k=5")
    e.emit("b5_hi", b5_hi, note="Burcroff Theorem 27 upper bound at k=5")
    e.emit("b6_lo", b6_lo, note="Burcroff Theorem 27 lower bound at k=6")
    e.emit("b6_hi", b6_hi, note="Burcroff Theorem 27 upper bound at k=6")
    e.emit("div6_q", div6_q, note="Quotient in 92 = 6 * 15 + 2")
    e.emit("div5_q", div5_q, note="Quotient in 55 = 5 * 11")

    # 6. Emit Table 1 rows safely from verified values
    k6_val = s66["longest_avoiding_length"] + 1
    k65_val = s65["longest_avoiding_length"] + 1
    rows = [
        f"(3,3) & ${t33}$ & ${t33}$ & ${t33}$ & L, S \\\\",
        f"(4,4) & ${k4_val}$ & ${k4_val}$ & ${k4_val}$ & L-lb, C, S \\\\",
        f"(5,5) & ${k5_val}$ & ${k5_val}$ & ${k5_val}$ & L+C, C, S \\\\",
        f"(6,6) & ${k6_val}$ & $\\geq {k6_val}$ & $\\geq {k6_val}$ & S; L for $\\geq {k6_val}$ \\\\",
        f"(2,4) & ${t24_bin}$ & ${t24_any}$ & ${t24_any}$ & L, S \\\\",
        f"(3,4) & ${t34_bin}$ & ${t34_any}$ & ${t34_any}$ & C, S; L for $N_2, \\geq {t34_any}$ \\\\",
        f"(3,5) & ${k35_2_val}$ & ${k35_any_val}$ & ${k35_any_val}$ & C, S; L-lb \\\\",
        f"(6,5) & ${k65_val}$ & ${k65_val}$ & ${k65_val}$ & S; L-lb (3 wts) \\\\",
    ]
    e.emit_table("values_table", "\n".join(rows))

    e.save()


if __name__ == "__main__":
    main()
