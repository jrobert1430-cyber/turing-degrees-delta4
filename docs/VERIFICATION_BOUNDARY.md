# Verification Boundary (`turing-degrees-delta4`)

This document states with full transparency what is **kernel-verified in Lean 4.36.0**, what is **explicitly parameterized from classical 1954–2011 computability theory**, and what remains **paper-level** in the chart-decoding layer.

## 1. 100% Kernel-Verified in Lean 4.36.0 (`0 sorry`, `0` custom axioms, `0` warnings)

1. **Pure-$\{\le\}$ First-Order Syntax & Prenex Engine (`TuringDelta4/Syntax.lean`):**
   - Tarski semantics `Formula.eval`, free-variable predicate `Formula.isFree`, quantifier-alternation predicates `Prenex`, `InSigma n`, `InPi n`, and all prenex closure rules (`inSigma_exList`, `inPi_allList`, `inPi_imp`, `inSigma_imp`, `inPi_neg`, `inSigma_neg`, `inPi_andList`, `inSigma_andList`).
2. **Concrete Closed $\Delta_4$ ASTs, Exact Quantifier Ranks & Parameter-Free Checks (`TuringDelta4/Delta4Formula.lean`):**
   - All $\Pi_1$ (`fJoin`, `fMeet`, `fSC`, `fIsLeast`), $\Sigma_2$ (`fW`, `fRail`, `fSortedRel2`, `fDegMap`, `fSep`), $\Pi_2$ (`fCOmegaRel`), and $\Pi_3$ (`fTargetJumpIdeal`, `fExactPairInduction`, `fOmitterValid`, `fChartIso`, `fCopyExt`, `fTableComplete`, `fArithExclusion`, `fVJumpCore`) formulas.
   - Exact kernel-verified $\Delta_4$ bounds: `jumpSigma4_inSigma4`, `jumpPi4_inPi4`, `iterJumpSigma4_inSigma4`, `iterJumpPi4_inPi4`, `zeroJumpSigma4_inSigma4`, `zeroJumpPi4_inPi4`.
   - Exact structural parameter-free checks (`isFree`): `jumpSigma4_free_vars`, `jumpPi4_free_vars`, `iterJumpSigma4_free_vars`, `iterJumpPi4_free_vars` ($\subseteq \{0, 1\}$), and `zeroJumpSigma4_free_vars`, `zeroJumpPi4_free_vars` ($\subseteq \{0\}$).
3. **Rigidity-Free Three-Chart Blocking-Degree & Soundness Core (`TuringDelta4/ThreeChartSemantics.lean`):**
   - `persistent_preserves_jump`, `non_jump_preserving_has_blocker`, `blocking_ideal_jump_preservation`, `accepted_three_chart_preserves_jump`, `exists_accepted_three_chart` — **all proved without global rigidity of $\mathcal{D}$**, depending only on the logic-free classical interface `ClassicalThreeChartAxioms`.
   - `binary_jump_delta4_definable`, `iterated_jump_delta4_definable`, `zero_jump_delta4_definable` (combining the kernel-verified prenex/blocking/soundness core with `ChartFormulaBridge`).
   - Isolated conditional corollary `blocking_ideal_fixes_element_of_global_rigidity` showing precisely where global rigidity enters for general arithmetic singletons.
4. **Non-Vacuity & Semantic Audit Gates (`TuringDelta4/NonVacuity.lean`):**
   - Concrete kernel-checked `Nonempty` witnesses for every logic-free interface (`DegreeStructure`, `ClassicalThreeChartAxioms`, `JumpIdeal`, `AcceptedThreeChart`), plus a nontrivial 2-element `Bool` model check (`bool_nontrivial_primitives`).
   - All 42 headline theorems pass `scripts/audit_axioms.lean` strictly within `[propext, Classical.choice, Quot.sound]` (with 3 zero-axiom theorems).

## 2. Parameterized Classical 1954–2011 Interface (`ClassicalThreeChartAxioms`)

Zero `Formula`/`eval`/`Prenex` fields appear in `ClassicalThreeChartAxioms` (passes logic-carrying-field audit with `0` flags). Every field corresponds to an established classical theorem verified directly against primary sources:
- `countableBound`: Kleene–Post (1954) / Spector (1956) exact pairs.
- `sw_ideal_equality`: Slaman–Woodin (*Definability in Degree Structures*, `sw.pdf`, Thms 3.2.3 & 3.2.4).
- `sw_local_auto`: Slaman–Woodin (`sw.pdf`, p. 48, Thm 4.1.4, using $\mathbf{0}'' \in I_0$).
- `sw_arith_presentation`: Slaman–Woodin (`sw.pdf`, p. 49, Thm 4.1.7, using $\mathbf{0}'' \in I$).
- `sw_persistent_extends`: Slaman–Woodin (`sw.pdf`, p. 57, Thm 4.4.3, using $\mathbf{0}'' \in I$).
- `shore_slaman_jump_inv`: Shore–Slaman (1999, *Math. Research Letters* 6(6):711–722, refereed).

**Explicitly NOT assumed:** Global rigidity of $(\mathcal{D}, \le_T)$ (`Aut(D) = {id}`, Sept 2026 unrefereed preprint).

## 3. Paper-Level Chart-Decoding Boundary (`ChartFormulaBridge`)

`ChartFormulaBridge` is intentionally isolated and explicitly marked as the paper-level bridge connecting `Formula.eval` on the concrete ASTs in `Delta4Formula.lean` to `AcceptedThreeChart A`. Under automated semantic-gate inspection, `ChartFormulaBridge` carries `Formula.eval` fields and is not inhabited on any 1-element poset (since `fRail` requires strict order $x < t$); its realization in $(\mathcal{D}, \le_T)$ rests on the paper-level chart compiler:
- Barmpalias–Lewis-Pye (2011, Thm 1.1) strong minimal covers of 2-random degrees + Fubini/relativized cone-null measure argument;
- Slaman–Woodin Lemma 3.1.7 countable-antichain $\Sigma_2$ selector `fW`;
- $\Sigma_2$ XOR-meet degree-output decoder `fDegMap` and double-cipher omitter `fSep` (as formulated in `Mira-Cult/math@67e4d74`);
- Sacks (1964) density + Jockusch–Shore (1984) $\Pi_2$ arithmetic-in predicate `fCOmegaRel` for target jump-ideal closure;
- Exact-pair Peano induction (`fExactPairInduction`) and finite subformula truth-table compilation for `BadJump(e, n)` and chart closure rules.

Mechanizing `ChartFormulaBridge` directly from a formal model of Turing machines and Lebesgue measure on $2^\omega$ in Lean 4 remains open future work.
