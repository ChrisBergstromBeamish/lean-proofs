"""Agent B (GEM-2B): build the per-theorem part of reports/GEM-2B_report.md from the Lean modules.

For every `theorem` (and every `def …_as_printed` / `…_stmt` Prop) of agent B's certified modules it
records: the docstring's claim ID, source location and class; the formal statement (the Lean text of
the signature); the explicit hypotheses (the binders whose names begin with h); the proof
dependencies (other declarations of agent B's modules named in the proof, and `Gemini.A.Defs` /
`Gemini.B.Data` names); the compilation result from reports/logs/B_<Module>.log; and the recorded
differences from the source wording (the DIFF table below, written by agent B).

    python reports/scripts/B_report_table.py      # writes reports/GEM-2B_part_theorems.md
"""
import re
from pathlib import Path

ROOT = Path(r"~/lean\gemini")
MODULES = ["JointMetric", "Reconstruction", "OverlapCurved", "BornExponent", "Coverage"]
NS = {"JointMetric": "GUT.JointMetric", "Reconstruction": "GUT.Reconstruction",
      "OverlapCurved": "GUT.OverlapCurved", "BornExponent": "GUT.BornExponent", "Coverage": "GUT.Coverage"}

# Differences between the formal statement and the source wording (or the contract's signature).
DIFF = {
    "AE_4_3_computed": "D1. PF E-13 decided: the defining formula AE L86 gives T = −T_disp; the printed T (AE L94) is the negative. Certified in the computed form; the printed relation is kept as the Prop `AE_4_3_as_printed` and refuted (`AE_4_3_as_printed_false`).",
    "AE_4_3_as_printed_false": "D1 (as above).",
    "AE_5_4_computed": "D2. PF E-14 decided: M = ΣK_ab∂ϕ_a⊗∂ϕ_b has rank ≤ 2, so the printed 'complete rank-4 … uniquely determining g up to Ω²' (AE L123–125) fails; M^(ortho) is not defined (UD). The contract's `theorem AE_5_4_as_printed` is a Prop here, refuted.",
    "AE_5_4_as_printed_false": "D2 (as above).",
    "AE_8_1": "D3. The script's data are generated constants of `Gemini.B.Data` (AE L168–184), not literals; values identical to the contract's.",
    "AE_6_2_algebra": "D4. Only the finite algebra of AE-6-2 (C-ML, UD E-37) is certified.",
    "C2_R8_2": "D5. Added the hypothesis `hout` (r' > 0), which P-C2-P05 states ('outward r' > 0', C2 L45) and the contract's signature omits; N' → 0 stays the hypothesis `hN'0` (E-22 not closed).",
    "C2_R11_1": "D6. C2-R11-1 is three theorems (k > 0, k = 0, k < 0: `C2_R11_1`, `_zero`, `_neg`); the Simpson run of the source is not checked (a report of a computation).",
    "C2_R5_1": "D7. As the contract; the let-variable l = x 1 is unfolded.",
    "AB_5_4_fubini": "D8. Only AB-5-4's double-integral step (AB-5-4 is C-ML, E-49); formalized as an iterated integral, so no Fubini exchange is needed and the hypothesis `hint` is unused.",
    "AB_6_4": "D9. (ii) is the integral of the radial component over S_r; the source's 'flux' wording is UNTRACED (the author's 'No flux' words).",
    "AB_11_2": "D10. The exponents are generated from the printed table (AB L196–205); two relations are added beside the contract's (M(r) = μ + 3L and M(r) = m, from M(r) = 4π∫μBs²ds), and ∇Φ is read from its printed row.",
    "AB_11_3": "D11. Data generated from AB L209–219; the 'Analytic Force' column is also checked against GM/r².",
    "AB_11_3_label_as_printed_fails": "D12. PF E-15 decided: the printed 'Computed −dΦ/dℓ' column is +dΦ/dℓ > 0 (also checked on the printed values themselves).",
    "AB_8_1": "D13. The convergence of ∫_r^∞B/s² (E-21) is the hypothesis `hint`, as the contract.",
    "AA_2_10": "D14. Conditional on AA-2-9 (C-ML, E-51) through `hcons` (V[ψ₀] = V), as C.5 requires.",
    "AA_1_4_i": "D15. AA-1-4 is two theorems, (i) and (ii).",
    "AA_3_2_i": "D16. Only part (i) of AA-3-2 is certified; (ii) is a goal in Targets.",
    "AA_2_12": "D17. On the domain q > 0 (E-25, `hq`), as the contract; conditional on AA-2-10 for the meaning of q.",
    "AF_15_6": "D18. Data generated from AF L877, L938; a = (κE/(2σ))√(2/π) with κE/σ = 0.02; the arithmetic is unconditional, while the meaning of u_min as a lower bound of u is AF-14-5's (conditional on AF-14-3, C-ML E-49).",
    "AF_15_5": "D19. Restated over the generated ledger (AF L840–875): every printed entry, not only the totals, is checked against the derived one.",
    "AF_5_4": "D20. The array (22) is built from the generated squared moduli (AF L223) and the phases of the same line; det and the selected states (41) likewise (AF L229, L383).",
    "AF_8_3": "D20 (as AF_5_4).",
    "AF_7_3": "D21. Conditional on AF-7-2 (class B, not completed here) through the explicit hypothesis `h72 : AF_7_2_stmt`.",
    "AF_8_5": "D21 (as AF_7_3).",
    "AF_15_4_shares": "D22. Uncovered case found: the contract's last conjunct (S₁ of |+−⟩ ≠ S₁ of c, or |β|² = 0) is false at q = 0, where every readout vanishes; the disjunct q = 0 is added.",
    "AF_14_7": "D23. The integrability hypothesis `hint` is unused (the reflection argument needs none); (II.16) is used as stated (its derivation is C-MD, AF-12-5).",
    "AF_14_7_clock": "D24. As the contract; the bounds u_min ≤ u ≤ 1 are hypotheses (they are AF-14-5's, conditional on AF-14-3).",
    "AF_12_8": "D25. As the contract; the hypothesis θ ≤ 1 is not needed.",
    "AF_4_2": "D26. As the contract (the same measure and kernel in all terms is the in-domain condition).",
    "AF_12_10_pde": "D27. As the contract; the linearity of the coordinate Laplacian on C² combinations is proved (`lap3_lincomb`).",
    "AA_2_11": "D28. As the contract; q = V|ψ|² is AA-2-10's, so the Born rule is DERIVED on AA's premises conditional on AA-2-9 (C.5).",
    "AF_13_1": "D29. As the contract; W's bounds [4Γq, 5Γq] are AF_13_1_bound's.",
    "C2_R7_1": "D30. P-C2-P06 (general relativity's, L3-USED) enters as the stated relations; the package's own clock relations are the work integral's (CS-6-1).",
    "AB_4_2": "D31. Test functions are C^∞, `ContDiff ℝ (⊤ : ℕ∞)`: at the pinned mathlib the contract's bare `⊤` is ω (analytic); compactly supported analytic functions vanish, so the contract's hypothesis would hold vacuously and the signed statement would be false. A signature change forced by the pinned mathlib, not a change of the claim.",
    "AB_9_3": "D31 (C^∞ test functions on ℝ × E3). Otherwise as the contract; finite propagation stays general relativity's premise (P-L3-RET), as AB L169 is edited.",
    "AB_9_1_phi": "D32. Only AB-9-1's Φ-conjunct (it is AB_9_3 under AB-9-1's hypotheses); the ψ-conjunct is `OverlapCurvedTargets.AB_9_1_psi_goal`. D31 applies.",
    "AB_7_1": "D33. Added the hypothesis ħ ≠ 0: at ħ = 0 the contract's signature is false (ψ = t, Φ = 0 satisfies the equation with ∂_tρ ≠ 0, J = 0). An uncovered case of the signature; the source has ħ > 0.",
    "AB_5_1": "D34. As the contract; the symmetry of γ⁻¹ comes from `SpatialMetric.hsymm`.",
    "AB_5_2": "D34 (as AB_5_1).",
    "AB_6_2": "D35. As the contract; the computation uses only a neighbourhood of q (r > 0, sin θ > 0).",
    "AB_7_2": "D36. As the contract (ħ > 0, ρ > 0 as stated).",
}

CLASS_RX = re.compile(r"class (A|B|C-ML|C-MD)")


def parse(module):
    text = (ROOT / "Gemini" / "B" / f"{module}.lean").read_text(encoding="utf-8")
    log = (ROOT / "reports" / "logs" / f"B_{module}.log").read_text(encoding="utf-8")
    axioms = dict(re.findall(r"^'(.+)' depends on axioms: (\[[^\]]*\])", log, re.M))
    names_all = set(re.findall(r"^(?:theorem|def|noncomputable def|structure)\s+([^\s(:{]+)", text, re.M))
    out = []
    rx = re.compile(r"^(theorem|def)\s+([^\s(:{]+)", re.M)
    for m in rx.finditer(text):
        kind, name = m.group(1), m.group(2)
        if kind == "def" and not (name.endswith("_as_printed") or name.endswith("_stmt")):
            continue
        before = text[: m.start()].rstrip()
        dm = re.search(r"(/--(?:(?!-/).)*-/)\Z", before, re.S)
        doc = dm.group(1) if dm else "/-- helper (mathematics, not a claim) -/"
        after = text[m.end():]
        if kind == "def":
            em = re.search(r"\n\s*\n", after)
            sig = after[: em.start()] if em else after
            body_start = 0
        else:
            nxtdecl = re.search(r"\n(/--|theorem |def |noncomputable def |end GUT)", after)
            scope = after[: nxtdecl.start()] if nxtdecl else after
            em = re.search(r":= by\b", scope) or re.search(r":=\s*\n|:= [^\n]*\n", scope)
            sig = after[: em.start()]
            body_start = em.start()
        # proof body: up to the next docstring or declaration
        rest = after[body_start:]
        nxt = re.search(r"\n(/--|theorem |def |noncomputable def |end GUT)", rest)
        body = rest[: nxt.start()] if nxt else rest
        doc1 = " ".join(doc[3:-2].split())
        cid = re.match(r"([A-Z0-9]+-[A-Z0-9.\-]+(?: \([^)]*\))?)", doc1)
        cls = CLASS_RX.search(doc1)
        hyps = re.findall(r"\((h[^\s:]*\s*:[^()]*(?:\([^()]*\)[^()]*)*)\)", sig)
        deps = sorted({n for n in names_all if n != name and re.search(r"\b" + re.escape(n) + r"\b", body)})
        data = sorted(set(re.findall(r"BData\.[A-Za-z0-9_]+", sig + body)))
        full = f"{NS[module]}.{name}"
        res = axioms.get(full)
        out.append({
            "name": full, "kind": kind, "cid": cid.group(1) if cid else "helper (mathematics, not a claim)",
            "cls": cls.group(1) if cls else "-", "doc": doc1, "sig": " ".join(sig.split()),
            "hyps": ["(" + " ".join(h.split()) + ")" for h in hyps], "deps": deps, "data": data,
            "res": ("checked, no error; #print axioms: " + res) if res else
                   ("checked, no error (a Prop, stated; no axiom audit applies)" if kind == "def" else "NOT FOUND IN LOG"),
            "diff": DIFF.get(name, "none recorded"),
        })
    return out


lines = ["## Part A · Every theorem of agent B's certified modules (prompt 2, item 6)", "",
         "Generated by `reports/scripts/B_report_table.py` from the Lean files and the logs. For each declaration: "
         "claim ID and source location (from its docstring), the formal statement (the Lean signature), the explicit "
         "hypotheses, the proof dependencies (declarations of agent B's modules used in the proof; generated data), the "
         "compilation result with the axiom audit, and the differences from the source wording (numbered D1 …).", ""]
total = 0
for mod in MODULES:
    items = parse(mod)
    lines += [f"### {mod} (`Gemini/B/{mod}.lean`, log `reports/logs/B_{mod}.log`)", ""]
    for it in items:
        total += 1
        lines.append(f"**`{it['name']}`** — {it['cid']}; class {it['cls']}")
        lines.append(f"- Statement: `{it['sig'].lstrip()}`")
        lines.append("- Hypotheses: " + ("; ".join(f"`{h}`" for h in it["hyps"]) if it["hyps"] else "none beyond the typed arguments"))
        deps = ", ".join(f"`{d}`" for d in it["deps"]) or "mathlib only"
        if it["data"]:
            deps += "; data " + ", ".join(f"`{d}`" for d in it["data"])
        lines.append(f"- Dependencies: {deps}")
        lines.append(f"- Result: {it['res']}")
        lines.append(f"- Difference from the source wording: {it['diff']}")
        lines.append("")
lines.insert(4, f"Declarations listed: {total}.")
lines.insert(5, "")
(ROOT / "reports" / "GEM-2B_part_theorems.md").write_text("\n".join(lines), encoding="utf-8")
print("declarations:", total)
