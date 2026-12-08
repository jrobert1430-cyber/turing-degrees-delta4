/-
  TuringDelta4/Delta4Formula.lean

  Concrete pure-order `L = {≤}` first-order ASTs and kernel-verified prenex
  quantifier-alternation bounds (`InSigma 4` and `InPi 4`) for:
    1. The binary Turing jump relation `w = x'` (`JumpSigma4`, `JumpPi4`);
    2. Every iterated Turing jump relation `w = x^(k)` (`IterJumpSigma4 k`,
       `IterJumpPi4 k`, uniform 4 quantifier blocks independent of `k`);
    3. Every finite Turing jump `0^(k)` (`ZeroJumpSigma4 k`, `ZeroJumpPi4 k`,
       uniform 4 quantifier blocks, zero global-rigidity assumption);
    4. All Σ₂ / Π₂ / Π₃ building blocks of the three-chart XOR-meet architecture:
       - Strong minimal cover `fSC` (Π₁)
       - Slaman–Woodin Lemma 3.1.7 selector `fW` (Σ₂)
       - Random-key rail selector `fRail` (Σ₂)
       - Positive sorted binary table `fSortedRel2` (Σ₂)
       - XOR-meet degree-output decoder `fDegMap` (Σ₂)
       - Double-cipher omitter graph `fSep` (Σ₂)
       - Jockusch–Shore relativized `C(v, w)` predicate `fCOmegaRel` (Π₂)
       - Target jump-ideal closure `fTargetJumpIdeal` (Π₃)
       - Exact-pair Peano induction `fExactPairInduction` (Π₃)
       - Chart isomorphism, ideal extension, and internal arithmetic exclusion `V_jump` (Π₃).

  Zero external dependencies, zero `sorry`, zero custom axioms.
-/

import TuringDelta4.Syntax

namespace TuringDelta4

open Formula

/-! ### Part 1: Quantifier-free and Π₁ order primitives -/

/-- Order equality `x = y` as `x ≤ y ∧ y ≤ x` (QF). -/
def fEq (x y : Nat) : Formula :=
  Formula.and (le x y) (le y x)

/-- Strict order `x < y` as `x ≤ y ∧ ¬(y ≤ x)` (QF). -/
def fLt (x y : Nat) : Formula :=
  Formula.and (le x y) (neg (le y x))

/-- Exact-pair membership `d ≤ p ∧ d ≤ q` (QF). -/
def fInIdeal (d p q : Nat) : Formula :=
  Formula.and (le d p) (le d q)

/-- Exact binary join `j = x ∨ y` using bound variable `u` (Π₁). -/
def fJoin (x y j u : Nat) : Formula :=
  andList [le x j, le y j, all u (imp (Formula.and (le x u) (le y u)) (le j u))]

/-- Exact binary meet `d = x ∧ y` using bound variable `u` (Π₁). -/
def fMeet (x y d u : Nat) : Formula :=
  andList [le d x, le d y, all u (imp (Formula.and (le u x) (le u y)) (le u d))]

/-- Strong minimal cover `SC(t, x)`: `x < t ∧ ∀ u, u < t → u ≤ x` (Π₁). -/
def fSC (t x u : Nat) : Formula :=
  Formula.and (fLt x t) (all u (imp (fLt u t) (le u x)))

/-- Least element `o` in `(D, ≤)`: `∀ d, o ≤ d` (Π₁). -/
def fIsLeast (o d : Nat) : Formula :=
  all d (le o d)

theorem isQF_fEq (x y : Nat) : isQF (fEq x y) := by
  simp [fEq, Formula.and, neg, isQF]

theorem isQF_fLt (x y : Nat) : isQF (fLt x y) := by
  simp [fLt, Formula.and, neg, isQF]

theorem isQF_fInIdeal (d p q : Nat) : isQF (fInIdeal d p q) := by
  simp [fInIdeal, Formula.and, neg, isQF]

theorem inPi1_fJoin (x y j u : Nat) : InPi 1 (fJoin x y j u) := by
  apply inPi_andList
  intro φ hφ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl
  · exact inPi_mono (inPi_qf (by simp [isQF]))
  · exact inPi_mono (inPi_qf (by simp [isQF]))
  · exact inPi_all (inPi_mono (inPi_qf (by simp [Formula.and, neg, isQF])))

theorem inPi1_fMeet (x y d u : Nat) : InPi 1 (fMeet x y d u) := by
  apply inPi_andList
  intro φ hφ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl
  · exact inPi_mono (inPi_qf (by simp [isQF]))
  · exact inPi_mono (inPi_qf (by simp [isQF]))
  · exact inPi_all (inPi_mono (inPi_qf (by simp [Formula.and, neg, isQF])))

theorem inPi1_fSC (t x u : Nat) : InPi 1 (fSC t x u) := by
  exact inPi_and (inPi_mono (inPi_qf (isQF_fLt x t)))
    (inPi_all (inPi_mono (inPi_qf (by simp [fLt, Formula.and, neg, isQF]))))

theorem inPi1_fIsLeast (o d : Nat) : InPi 1 (fIsLeast o d) :=
  inPi_all (inPi_mono (inPi_qf (by simp [isQF])))

/-! ### Part 2: Σ₂ decoders (Slaman–Woodin `W`, random rail `N_r`, sorted tables, XOR-meet `F_c`, omitter `Sep`) -/

/-- Slaman–Woodin Lemma 3.1.7 selector `W(t; g1, g2)` (Σ₂):
    `∃ v, v ≰ t ∧ (∀ u, t ≤ u ∧ g1 ≤ u → v ≤ u) ∧ (∀ u, t ≤ u ∧ g2 ≤ u → v ≤ u)`. -/
def fW (t g1 g2 v u : Nat) : Formula :=
  ex v (andList [
    neg (le v t),
    all u (imp (Formula.and (le t u) (le g1 u)) (le v u)),
    all u (imp (Formula.and (le t u) (le g2 u)) (le v u))
  ])

theorem inSigma2_fW (t g1 g2 v u : Nat) : InSigma 2 (fW t g1 g2 v u) := by
  apply inSigma_ex
  have hpi : InPi 1 (andList [
      neg (le v t),
      all u (imp (Formula.and (le t u) (le g1 u)) (le v u)),
      all u (imp (Formula.and (le t u) (le g2 u)) (le v u))]) := by
    apply inPi_andList
    intro φ hφ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl
    · exact inPi_mono (inPi_qf (by simp [neg, isQF]))
    · exact inPi_all (inPi_mono (inPi_qf (by simp [Formula.and, neg, isQF])))
    · exact inPi_all (inPi_mono (inPi_qf (by simp [Formula.and, neg, isQF])))
  exact inSigma_lift hpi

/-- Random-key rail selector `N_r(x; b*, a, g1, g2)` (Σ₂):
    `∃ t, x ≤ b* ∧ t ≤ a ∧ t ≰ b* ∧ W(t; g1, g2) ∧ SC(t, x)`. -/
def fRail (x bStar aCov g1 g2 t v u : Nat) : Formula :=
  ex t (andList [
    le x bStar,
    le t aCov,
    neg (le t bStar),
    fW t g1 g2 v u,
    fSC t x u
  ])

theorem inSigma2_fRail (x bStar aCov g1 g2 t v u : Nat) :
    InSigma 2 (fRail x bStar aCov g1 g2 t v u) := by
  apply inSigma_ex
  apply inSigma_andList
  intro φ hφ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl
  · exact inSigma_mono (inSigma_mono (inSigma_qf (by simp [isQF])))
  · exact inSigma_mono (inSigma_mono (inSigma_qf (by simp [isQF])))
  · exact inSigma_mono (inSigma_mono (inSigma_qf (by simp [neg, isQF])))
  · exact inSigma2_fW t g1 g2 v u
  · exact inSigma_lift (inPi1_fSC t x u)

/-- Positive sorted binary table `R(x, y)` guarded by rails `r1, r2` (Σ₂):
    `N_r1(x) ∧ N_r2(y) ∧ ∃ j, Join(x, y, j) ∧ j ≤ b* ∧ W(j; w1, w2)`. -/
def fSortedRel2 (x y bStar aCov g1a g1b g2a g2b w1 w2 j t v u : Nat) : Formula :=
  andList [
    fRail x bStar aCov g1a g1b t v u,
    fRail y bStar aCov g2a g2b t v u,
    ex j (andList [fJoin x y j u, le j bStar, fW j w1 w2 v u])
  ]

theorem inSigma2_fSortedRel2 (x y bStar aCov g1a g1b g2a g2b w1 w2 j t v u : Nat) :
    InSigma 2 (fSortedRel2 x y bStar aCov g1a g1b g2a g2b w1 w2 j t v u) := by
  apply inSigma_andList
  intro φ hφ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl
  · exact inSigma2_fRail x bStar aCov g1a g1b t v u
  · exact inSigma2_fRail y bStar aCov g2a g2b t v u
  · apply inSigma_ex
    apply inSigma_andList
    intro ψ hψ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
    rcases hψ with rfl | rfl | rfl
    · exact inSigma_lift (inPi1_fJoin x y j u)
    · exact inSigma_mono (inSigma_mono (inSigma_qf (by simp [isQF])))
    · exact inSigma2_fW j w1 w2 v u

/-- XOR-meet degree-output decoder `F_c(i, d)` (Σ₂):
    `N_0(i) ∧ ∃ j, Join(i, h_c, j) ∧ Meet(j, b_{D,c}, d)`. -/
def fDegMap (i d bStar aCov g0a g0b hC bDC j t v u : Nat) : Formula :=
  Formula.and (fRail i bStar aCov g0a g0b t v u)
      (ex j (Formula.and (fJoin i hC j u) (fMeet j bDC d u)))

theorem inSigma2_fDegMap (i d bStar aCov g0a g0b hC bDC j t v u : Nat) :
    InSigma 2 (fDegMap i d bStar aCov g0a g0b hC bDC j t v u) := by
  apply inSigma_and
  · exact inSigma2_fRail i bStar aCov g0a g0b t v u
  · apply inSigma_ex
    exact inSigma_lift (inPi_and (inPi1_fJoin i hC j u) (inPi1_fMeet j bDC d u))

/-- Double-cipher omitter graph `Sep(i, o)` (Σ₂):
    `∃ j1 m1 j2, Join(i, h1, j1) ∧ Meet(j1, bU, m1) ∧ Join(m1, h2, j2) ∧ Meet(j2, bG, o)`. -/
def fSep (i o h1 h2 bU bG j1 m1 j2 u : Nat) : Formula :=
  exList [j1, m1, j2] (andList [
    fJoin i h1 j1 u,
    fMeet j1 bU m1 u,
    fJoin m1 h2 j2 u,
    fMeet j2 bG o u
  ])

theorem inSigma2_fSep (i o h1 h2 bU bG j1 m1 j2 u : Nat) :
    InSigma 2 (fSep i o h1 h2 bU bG j1 m1 j2 u) := by
  apply inSigma_exList
  have hpi : InPi 1 (andList [
      fJoin i h1 j1 u, fMeet j1 bU m1 u, fJoin m1 h2 j2 u, fMeet j2 bG o u]) := by
    apply inPi_andList
    intro φ hφ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl | rfl
    · exact inPi1_fJoin i h1 j1 u
    · exact inPi1_fMeet j1 bU m1 u
    · exact inPi1_fJoin m1 h2 j2 u
    · exact inPi1_fMeet j2 bG o u
  exact inSigma_lift hpi

/-! ### Part 3: Π₂ Jockusch–Shore predicate `C(v, w)` and Π₃ normal-form combinators -/

/-- Jockusch–Shore relativized arithmetic-in witness predicate `C(v, w)` (Π₂):
    `v ≤ w ∧ ∀ z j, (v ≤ z ∧ Join(z, w, j)) → (j = z ∨ ∃ u, z < u ∧ u < j)`. -/
def fCOmegaRel (v w z j m u : Nat) : Formula :=
  Formula.and (le v w)
    (allList [z, j]
      (imp (Formula.and (le v z) (fJoin z w j u))
           (Formula.or (fEq j z) (ex m (Formula.and (fLt z m) (fLt m j))))))

theorem inPi2_fCOmegaRel (v w z j m u : Nat) : InPi 2 (fCOmegaRel v w z j m u) := by
  apply inPi_and
  · exact inPi_mono (inPi_mono (inPi_qf (by simp [isQF])))
  · apply inPi_allList
    have hant : InPi 1 (Formula.and (le v z) (fJoin z w j u)) :=
      inPi_and (inPi_mono (inPi_qf (by simp [isQF]))) (inPi1_fJoin z w j u)
    have hcons : InSigma 1 (Formula.or (fEq j z) (ex m (Formula.and (fLt z m) (fLt m j)))) :=
      inSigma_or (inSigma_mono (inSigma_qf (isQF_fEq j z)))
        (inSigma_ex (inSigma_mono (inSigma_qf (by simp [fLt, Formula.and, neg, isQF]))))
    exact inPi_lift (inSigma_imp hant hcons)

/-- Key Π₃ local schema combinator: `∀ vs, α → β` with `α, β ∈ Σ₂` is literally `InPi 3`. -/
theorem inPi3_allList_imp_sigma2 {vs : List Nat} {α β : Formula}
    (hα : InSigma 2 α) (hβ : InSigma 2 β) :
    InPi 3 (allList vs (imp α β)) := by
  apply inPi_allList
  exact inPi_imp (inSigma_mono hα) (inPi_lift hβ)

/-- Key Π₃ local existential combinator: `∀ vs, α → ∃ ws, β` with `α, β ∈ Σ₂` is literally `InPi 3`. -/
theorem inPi3_allList_imp_exList_sigma2 {vs ws : List Nat} {α β : Formula}
    (hα : InSigma 2 α) (hβ : InSigma 2 β) :
    InPi 3 (allList vs (imp α (exList ws β))) :=
  inPi3_allList_imp_sigma2 hα (inSigma_exList hβ)

/-- Target jump-ideal closure (Π₃):
    `∀ v u j w, (I(v) ∧ Join(u, v, j) ∧ j < w ∧ C(v, w)) → I(u)`. -/
def fTargetJumpIdeal (p q v u j w z j' m u' : Nat) : Formula :=
  allList [v, u, j, w]
    (imp (andList [fInIdeal v p q, fJoin u v j u', fLt j w, fCOmegaRel v w z j' m u'])
         (fInIdeal u p q))

theorem inPi3_fTargetJumpIdeal (p q v u j w z j' m u' : Nat) :
    InPi 3 (fTargetJumpIdeal p q v u j w z j' m u') := by
  apply inPi_allList
  have hant : InPi 2 (andList [fInIdeal v p q, fJoin u v j u', fLt j w, fCOmegaRel v w z j' m u']) := by
    apply inPi_andList
    intro φ hφ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl | rfl
    · exact inPi_mono (inPi_mono (inPi_qf (isQF_fInIdeal v p q)))
    · exact inPi_mono (inPi1_fJoin u v j u')
    · exact inPi_mono (inPi_mono (inPi_qf (isQF_fLt j w)))
    · exact inPi2_fCOmegaRel v w z j' m u'
  have hcons : InSigma 2 (fInIdeal u p q) :=
    inSigma_mono (inSigma_mono (inSigma_qf (isQF_fInIdeal u p q)))
  exact inPi_lift (inSigma_imp hant hcons)

/-- Exact-pair Peano induction check (Π₃): negation of the Σ₃ witness
    `∃ p q n, N_0(n) ∧ I(zN; p, q) ∧ ¬I(n; p, q) ∧ ∀ a b, (N_0(a) ∧ N_0(b) ∧ S(a, b) ∧ I(a; p, q)) → I(b; p, q)`. -/
def fExactPairInduction (zN bStar aCov g0a g0b g1a g1b s1 s2
    p q n a b j t v u : Nat) : Formula :=
  neg (exList [p, q, n] (andList [
    fRail n bStar aCov g0a g0b t v u,
    fInIdeal zN p q,
    neg (fInIdeal n p q),
    allList [a, b] (imp (andList [
      fRail a bStar aCov g0a g0b t v u,
      fRail b bStar aCov g0a g0b t v u,
      fSortedRel2 a b bStar aCov g0a g0b g1a g1b s1 s2 j t v u,
      fInIdeal a p q
    ]) (fInIdeal b p q))
  ]))

theorem inPi3_fExactPairInduction (zN bStar aCov g0a g0b g1a g1b s1 s2
    p q n a b j t v u : Nat) :
    InPi 3 (fExactPairInduction zN bStar aCov g0a g0b g1a g1b s1 s2
              p q n a b j t v u) := by
  apply inPi_neg
  apply inSigma_exList
  apply inSigma_andList
  intro φ hφ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl
  · exact inSigma_mono (inSigma2_fRail n bStar aCov g0a g0b t v u)
  · exact inSigma_mono (inSigma_mono (inSigma_mono (inSigma_qf (isQF_fInIdeal zN p q))))
  · exact inSigma_mono (inSigma_mono (inSigma_mono (inSigma_qf (by simp [fInIdeal, Formula.and, neg, isQF]))))
  · have hpi2 : InPi 2 (allList [a, b] (imp (andList [
        fRail a bStar aCov g0a g0b t v u,
        fRail b bStar aCov g0a g0b t v u,
        fSortedRel2 a b bStar aCov g0a g0b g1a g1b s1 s2 j t v u,
        fInIdeal a p q]) (fInIdeal b p q))) := by
      apply inPi_allList
      have hant : InSigma 2 (andList [
          fRail a bStar aCov g0a g0b t v u,
          fRail b bStar aCov g0a g0b t v u,
          fSortedRel2 a b bStar aCov g0a g0b g1a g1b s1 s2 j t v u,
          fInIdeal a p q]) := by
        apply inSigma_andList
        intro ψ hψ
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
        rcases hψ with rfl | rfl | rfl | rfl
        · exact inSigma2_fRail a bStar aCov g0a g0b t v u
        · exact inSigma2_fRail b bStar aCov g0a g0b t v u
        · exact inSigma2_fSortedRel2 a b bStar aCov g0a g0b g1a g1b s1 s2 j t v u
        · exact inSigma_mono (inSigma_mono (inSigma_qf (isQF_fInIdeal a p q)))
      exact inPi_imp hant (inPi_mono (inPi_mono (inPi_qf (isQF_fInIdeal b p q))))
    exact inSigma_lift hpi2

/-- Omitter validity checks (Π₃):
    (1) `∀ n, N_0(n) → ∃ o, Sep(n, o) ∧ n ≰ o`;
    (2) `∀ n m o, (N_0(n) ∧ N_0(m) ∧ Sep(n, o) ∧ ¬(m = n)) → m ≤ o`. -/
def fOmitterValid (bStar aCov g0a g0b h1 h2 bU bG n m o j1 m1 j2 t v u : Nat) : Formula :=
  Formula.and
    (all n (imp (fRail n bStar aCov g0a g0b t v u)
                (ex o (Formula.and (fSep n o h1 h2 bU bG j1 m1 j2 u) (neg (le n o))))))
    (allList [n, m, o]
      (imp (andList [
        fRail n bStar aCov g0a g0b t v u,
        fRail m bStar aCov g0a g0b t v u,
        fSep n o h1 h2 bU bG j1 m1 j2 u,
        neg (fEq m n)
      ]) (le m o)))

theorem inPi3_fOmitterValid (bStar aCov g0a g0b h1 h2 bU bG n m o j1 m1 j2 t v u : Nat) :
    InPi 3 (fOmitterValid bStar aCov g0a g0b h1 h2 bU bG n m o j1 m1 j2 t v u) := by
  apply inPi_and
  · have hcons : InSigma 2 (ex o (Formula.and (fSep n o h1 h2 bU bG j1 m1 j2 u) (neg (le n o)))) :=
      inSigma_ex (inSigma_and (inSigma2_fSep n o h1 h2 bU bG j1 m1 j2 u)
        (inSigma_mono (inSigma_mono (inSigma_qf (by simp [neg, isQF])))))
    exact inPi_all (inPi_imp (inSigma_mono (inSigma2_fRail n bStar aCov g0a g0b t v u)) (inPi_lift hcons))
  · apply inPi_allList
    have hant : InSigma 2 (andList [
        fRail n bStar aCov g0a g0b t v u,
        fRail m bStar aCov g0a g0b t v u,
        fSep n o h1 h2 bU bG j1 m1 j2 u,
        neg (fEq m n)]) := by
      apply inSigma_andList
      intro φ hφ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
      rcases hφ with rfl | rfl | rfl | rfl
      · exact inSigma2_fRail n bStar aCov g0a g0b t v u
      · exact inSigma2_fRail m bStar aCov g0a g0b t v u
      · exact inSigma2_fSep n o h1 h2 bU bG j1 m1 j2 u
      · exact inSigma_mono (inSigma_mono (inSigma_qf (by simp [fEq, Formula.and, neg, isQF])))
    exact inPi_mono (inPi_imp hant (inPi_mono (inPi_mono (inPi_qf (by simp [isQF])))))

/-- Chart isomorphism check for chart `c` (Π₃):
    totality on `N_0`, single-valuedness, lands in `I_c`, onto `I_c`, and order-iso vs `Red_c`. -/
def fChartIso (bStar aCov g0a g0b g1a g1b pC qC hC bDC r1 r2
    i i' d d' j t v u : Nat) : Formula :=
  let rail := fun x => fRail x bStar aCov g0a g0b t v u
  let map := fun x y => fDegMap x y bStar aCov g0a g0b hC bDC j t v u
  let red := fun x y => fSortedRel2 x y bStar aCov g0a g0b g1a g1b r1 r2 j t v u
  andList [
    all i (imp (rail i) (ex d (map i d))),
    allList [i, d, d'] (imp (Formula.and (map i d) (map i d')) (fEq d d')),
    allList [i, d] (imp (map i d) (fInIdeal d pC qC)),
    all d (imp (fInIdeal d pC qC) (ex i (map i d))),
    allList [i, i', d, d'] (imp (andList [map i d, map i' d', le d d']) (red i i')),
    allList [i, i', d, d'] (imp (andList [map i d, map i' d', red i i']) (le d d'))
  ]

theorem inPi3_fChartIso (bStar aCov g0a g0b g1a g1b pC qC hC bDC r1 r2
    i i' d d' j t v u : Nat) :
    InPi 3 (fChartIso bStar aCov g0a g0b g1a g1b pC qC hC bDC r1 r2
              i i' d d' j t v u) := by
  apply inPi_andList
  intro φ hφ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl
  · exact inPi_all (inPi_imp (inSigma_mono (inSigma2_fRail i bStar aCov g0a g0b t v u))
      (inPi_lift (inSigma_ex (inSigma2_fDegMap i d bStar aCov g0a g0b hC bDC j t v u))))
  · apply inPi_allList
    exact inPi_mono (inPi_imp
      (inSigma_and (inSigma2_fDegMap i d bStar aCov g0a g0b hC bDC j t v u)
                   (inSigma2_fDegMap i d' bStar aCov g0a g0b hC bDC j t v u))
      (inPi_mono (inPi_mono (inPi_qf (isQF_fEq d d')))))
  · apply inPi_allList
    exact inPi_mono (inPi_imp
      (inSigma2_fDegMap i d bStar aCov g0a g0b hC bDC j t v u)
      (inPi_mono (inPi_mono (inPi_qf (isQF_fInIdeal d pC qC)))))
  · exact inPi_all (inPi_imp
      (inSigma_mono (inSigma_mono (inSigma_mono (inSigma_qf (isQF_fInIdeal d pC qC)))))
      (inPi_lift (inSigma_ex (inSigma2_fDegMap i d bStar aCov g0a g0b hC bDC j t v u))))
  · apply inPi_allList
    have hant : InSigma 2 (andList [
        fDegMap i d bStar aCov g0a g0b hC bDC j t v u,
        fDegMap i' d' bStar aCov g0a g0b hC bDC j t v u,
        le d d']) := by
      apply inSigma_andList
      intro ψ hψ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl
      · exact inSigma2_fDegMap i d bStar aCov g0a g0b hC bDC j t v u
      · exact inSigma2_fDegMap i' d' bStar aCov g0a g0b hC bDC j t v u
      · exact inSigma_mono (inSigma_mono (inSigma_qf (by simp [isQF])))
    exact inPi_imp (inSigma_mono hant)
      (inPi_lift (inSigma2_fSortedRel2 i i' bStar aCov g0a g0b g1a g1b r1 r2 j t v u))
  · apply inPi_allList
    have hant : InSigma 2 (andList [
        fDegMap i d bStar aCov g0a g0b hC bDC j t v u,
        fDegMap i' d' bStar aCov g0a g0b hC bDC j t v u,
        fSortedRel2 i i' bStar aCov g0a g0b g1a g1b r1 r2 j t v u]) := by
      apply inSigma_andList
      intro ψ hψ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl
      · exact inSigma2_fDegMap i d bStar aCov g0a g0b hC bDC j t v u
      · exact inSigma2_fDegMap i' d' bStar aCov g0a g0b hC bDC j t v u
      · exact inSigma2_fSortedRel2 i i' bStar aCov g0a g0b g1a g1b r1 r2 j t v u
    exact inPi_mono (inPi_imp hant (inPi_mono (inPi_mono (inPi_qf (by simp [isQF])))))

/-- Ideal inclusion + copy-table extension check `f_hi ⊇ f_lo` (Π₃). -/
def fCopyExt (bStar aCov g0a g0b g1a g1b pLo qLo hLo bDLo pHi qHi hHi bDHi cp1 cp2
    i k d e j t v u : Nat) : Formula :=
  andList [
    all d (imp (fInIdeal d pLo qLo) (fInIdeal d pHi qHi)),
    all i (imp (fRail i bStar aCov g0a g0b t v u)
               (ex k (fSortedRel2 i k bStar aCov g0a g0b g1a g1b cp1 cp2 j t v u))),
    allList [i, k, d, e]
      (imp (andList [
        fSortedRel2 i k bStar aCov g0a g0b g1a g1b cp1 cp2 j t v u,
        fDegMap i d bStar aCov g0a g0b hLo bDLo j t v u,
        fDegMap k e bStar aCov g0a g0b hHi bDHi j t v u
      ]) (fEq d e))
  ]

theorem inPi3_fCopyExt (bStar aCov g0a g0b g1a g1b pLo qLo hLo bDLo pHi qHi hHi bDHi cp1 cp2
    i k d e j t v u : Nat) :
    InPi 3 (fCopyExt bStar aCov g0a g0b g1a g1b pLo qLo hLo bDLo pHi qHi hHi bDHi cp1 cp2
              i k d e j t v u) := by
  apply inPi_andList
  intro φ hφ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl
  · exact inPi_mono (inPi_mono (inPi_all (inPi_mono (inPi_qf (by simp [fInIdeal, Formula.and, neg, isQF])))))
  · exact inPi_all (inPi_imp (inSigma_mono (inSigma2_fRail i bStar aCov g0a g0b t v u))
      (inPi_lift (inSigma_ex (inSigma2_fSortedRel2 i k bStar aCov g0a g0b g1a g1b cp1 cp2 j t v u))))
  · apply inPi_allList
    have hant : InSigma 2 (andList [
        fSortedRel2 i k bStar aCov g0a g0b g1a g1b cp1 cp2 j t v u,
        fDegMap i d bStar aCov g0a g0b hLo bDLo j t v u,
        fDegMap k e bStar aCov g0a g0b hHi bDHi j t v u]) := by
      apply inSigma_andList
      intro ψ hψ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl
      · exact inSigma2_fSortedRel2 i k bStar aCov g0a g0b g1a g1b cp1 cp2 j t v u
      · exact inSigma2_fDegMap i d bStar aCov g0a g0b hLo bDLo j t v u
      · exact inSigma2_fDegMap k e bStar aCov g0a g0b hHi bDHi j t v u
    exact inPi_mono (inPi_imp hant (inPi_mono (inPi_mono (inPi_qf (isQF_fEq d e)))))

/-- Positive/complement table completeness & disjointness on typed rails (Π₃). -/
def fTableComplete (bStar aCov g0a g0b g1a g1b p1 p2 c1 c2 a b j t v u : Nat) : Formula :=
  Formula.and
    (allList [a, b] (neg (Formula.and
      (fSortedRel2 a b bStar aCov g0a g0b g1a g1b p1 p2 j t v u)
      (fSortedRel2 a b bStar aCov g0a g0b g1a g1b c1 c2 j t v u))))
    (allList [a, b] (imp
      (Formula.and (fRail a bStar aCov g0a g0b t v u) (fRail b bStar aCov g1a g1b t v u))
      (Formula.or (fSortedRel2 a b bStar aCov g0a g0b g1a g1b p1 p2 j t v u)
          (fSortedRel2 a b bStar aCov g0a g0b g1a g1b c1 c2 j t v u))))

theorem inPi3_fTableComplete (bStar aCov g0a g0b g1a g1b p1 p2 c1 c2 a b j t v u : Nat) :
    InPi 3 (fTableComplete bStar aCov g0a g0b g1a g1b p1 p2 c1 c2 a b j t v u) := by
  apply inPi_and
  · apply inPi_allList
    exact inPi_mono (inPi_neg (inSigma_and
      (inSigma2_fSortedRel2 a b bStar aCov g0a g0b g1a g1b p1 p2 j t v u)
      (inSigma2_fSortedRel2 a b bStar aCov g0a g0b g1a g1b c1 c2 j t v u)))
  · apply inPi_allList
    exact inPi_imp
      (inSigma_mono (inSigma_and (inSigma2_fRail a bStar aCov g0a g0b t v u)
                   (inSigma2_fRail b bStar aCov g1a g1b t v u)))
      (inPi_lift (inSigma_or
        (inSigma2_fSortedRel2 a b bStar aCov g0a g0b g1a g1b p1 p2 j t v u)
        (inSigma2_fSortedRel2 a b bStar aCov g0a g0b g1a g1b c1 c2 j t v u)))

/-- Internal arithmetic exclusion `¬ ∃ e n, BadJump(e, n)` (Π₂ ⊆ Π₃) over the
    verified positive `BadJump` table `(bj1, bj2)`. -/
def fArithExclusion (bStar aCov g0a g0b g1a g1b bj1 bj2 e n j t v u : Nat) : Formula :=
  allList [e, n]
    (imp (Formula.and (fRail e bStar aCov g0a g0b t v u) (fRail n bStar aCov g1a g1b t v u))
         (neg (fSortedRel2 e n bStar aCov g0a g0b g1a g1b bj1 bj2 j t v u)))

theorem inPi3_fArithExclusion (bStar aCov g0a g0b g1a g1b bj1 bj2 e n j t v u : Nat) :
    InPi 3 (fArithExclusion bStar aCov g0a g0b g1a g1b bj1 bj2 e n j t v u) := by
  apply inPi_allList
  exact inPi_mono (inPi_imp
    (inSigma_and (inSigma2_fRail e bStar aCov g0a g0b t v u)
                 (inSigma2_fRail n bStar aCov g1a g1b t v u))
    (inPi_neg (inSigma2_fSortedRel2 e n bStar aCov g0a g0b g1a g1b bj1 bj2 j t v u)))

/-! ### Part 4: Concrete Three-Chart Π₃ Verifier `V_jump` and Closed Δ₄ Headline Formulas -/

/-- Canonical variable indices for the three-chart tuple `C̄` (disjoint from `{0, 1}`). -/
abbrev vBStar : Nat := 10
abbrev vACov  : Nat := 11
abbrev vZN    : Nat := 12
abbrev vODeg  : Nat := 13
abbrev vG0a   : Nat := 14
abbrev vG0b   : Nat := 15
abbrev vG1a   : Nat := 16
abbrev vG1b   : Nat := 17
abbrev vHSep1 : Nat := 18
abbrev vHSep2 : Nat := 19
abbrev vBU    : Nat := 20
abbrev vBG    : Nat := 21
abbrev vS1    : Nat := 22
abbrev vS2    : Nat := 23
abbrev vR0a   : Nat := 24
abbrev vR0b   : Nat := 25
abbrev vR1a   : Nat := 26
abbrev vR1b   : Nat := 27
abbrev vR2a   : Nat := 28
abbrev vR2b   : Nat := 29
abbrev vCp01a : Nat := 30
abbrev vCp01b : Nat := 31
abbrev vCp12a : Nat := 32
abbrev vCp12b : Nat := 33
abbrev vJmp0a : Nat := 34
abbrev vJmp0b : Nat := 35
abbrev vBJ1   : Nat := 36
abbrev vBJ2   : Nat := 37
abbrev vBJC1  : Nat := 38
abbrev vBJC2  : Nat := 39
abbrev vP0    : Nat := 40
abbrev vQ0    : Nat := 41
abbrev vH0    : Nat := 42
abbrev vBD0   : Nat := 43
abbrev vP1    : Nat := 44
abbrev vQ1    : Nat := 45
abbrev vH1    : Nat := 46
abbrev vBD1   : Nat := 47
abbrev vP2    : Nat := 48
abbrev vQ2    : Nat := 49
abbrev vH2    : Nat := 50
abbrev vBD2   : Nat := 51
abbrev vI0    : Nat := 52
abbrev vI1    : Nat := 53

/-- Base list of 44 existentially quantified chart-tuple variables (`10..53`). -/
def chartVars : List Nat :=
  List.range' 10 44

/-- Local bound variables strictly above all free, chart, and chain variables. -/
def locVar (base offset : Nat) : Nat := base + offset

/-- Combined Π₃ three-chart jump verifier `V_jump` (free variables strictly inside `chartVars`). -/
def fVJumpCore (base : Nat) : Formula :=
  let b := locVar base
  andList [
    fIsLeast vODeg (b 0),
    fOmitterValid vBStar vACov vG0a vG0b vHSep1 vHSep2 vBU vBG
      (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7) (b 8),
    fExactPairInduction vZN vBStar vACov vG0a vG0b vG1a vG1b vS1 vS2
      (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7) (b 8),
    fTargetJumpIdeal vP0 vQ0 (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7),
    fTargetJumpIdeal vP1 vQ1 (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7),
    fTargetJumpIdeal vP2 vQ2 (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7),
    fChartIso vBStar vACov vG0a vG0b vG1a vG1b vP0 vQ0 vH0 vBD0 vR0a vR0b
      (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7),
    fChartIso vBStar vACov vG0a vG0b vG1a vG1b vP1 vQ1 vH1 vBD1 vR1a vR1b
      (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7),
    fChartIso vBStar vACov vG0a vG0b vG1a vG1b vP2 vQ2 vH2 vBD2 vR2a vR2b
      (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7),
    fCopyExt vBStar vACov vG0a vG0b vG1a vG1b vP0 vQ0 vH0 vBD0 vP1 vQ1 vH1 vBD1 vCp01a vCp01b
      (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7),
    fCopyExt vBStar vACov vG0a vG0b vG1a vG1b vP1 vQ1 vH1 vBD1 vP2 vQ2 vH2 vBD2 vCp12a vCp12b
      (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7),
    fTableComplete vBStar vACov vG0a vG0b vG1a vG1b vBJ1 vBJ2 vBJC1 vBJC2
      (b 0) (b 1) (b 2) (b 3) (b 4) (b 5),
    fArithExclusion vBStar vACov vG0a vG0b vG1a vG1b vBJ1 vBJ2
      (b 0) (b 1) (b 2) (b 3) (b 4) (b 5)
  ]

theorem inPi3_fVJumpCore (base : Nat) : InPi 3 (fVJumpCore base) := by
  apply inPi_andList
  intro φ hφ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact inPi_mono (inPi_mono (inPi1_fIsLeast vODeg _))
  · exact inPi3_fOmitterValid ..
  · exact inPi3_fExactPairInduction ..
  · exact inPi3_fTargetJumpIdeal ..
  · exact inPi3_fTargetJumpIdeal ..
  · exact inPi3_fTargetJumpIdeal ..
  · exact inPi3_fChartIso ..
  · exact inPi3_fChartIso ..
  · exact inPi3_fChartIso ..
  · exact inPi3_fCopyExt ..
  · exact inPi3_fCopyExt ..
  · exact inPi3_fTableComplete ..
  · exact inPi3_fArithExclusion ..

/-- Chart-0 jump-step chain of length `k`: `RowJump0(i_0, i_1) ∧ ... ∧ RowJump0(i_{k-1}, i_k)` (Σ₂). -/
def fJumpChain (base : Nat) : List Nat → Formula
  | a :: b :: rest =>
      Formula.and
        (fSortedRel2 a b vBStar vACov vG0a vG0b vG1a vG1b vJmp0a vJmp0b
          (locVar base 4) (locVar base 5) (locVar base 6) (locVar base 7))
        (fJumpChain base (b :: rest))
  | _ => top

theorem inSigma2_fJumpChain (base : Nat) (lbls : List Nat) :
    InSigma 2 (fJumpChain base lbls) := by
  induction lbls with
  | nil => exact inSigma_mono (inSigma_mono (inSigma_qf ⟨trivial, trivial⟩))
  | cons a rest ih =>
    cases rest with
    | nil => exact inSigma_mono (inSigma_mono (inSigma_qf ⟨trivial, trivial⟩))
    | cons b rest' =>
      exact inSigma_and (inSigma2_fSortedRel2 ..) ih

/-! ### Headline Δ₄ Formulas: Binary Jump `w = x'`, Iterated Jumps `w = x^(k)`, and `0^(k)` -/

/-- Parameter-free Σ₄ formula for the binary Turing jump relation `w = x'` (free vars: `0 = x`, `1 = w`). -/
def JumpSigma4 : Formula :=
  let b := locVar 200
  exList chartVars (andList [
    fVJumpCore 200,
    fSortedRel2 vI0 vI1 vBStar vACov vG0a vG0b vG1a vG1b vJmp0a vJmp0b (b 4) (b 5) (b 6) (b 7),
    fDegMap vI0 0 vBStar vACov vG0a vG0b vH0 vBD0 (b 4) (b 5) (b 6) (b 7),
    fDegMap vI1 1 vBStar vACov vG0a vG0b vH0 vBD0 (b 4) (b 5) (b 6) (b 7)
  ])

/-- Parameter-free Π₄ formula for the binary Turing jump relation `w = x'` (free vars: `0 = x`, `1 = w`),
    obtained by negating the Σ₄ complement formula `∃ C̄, V_jump(C̄) ∧ RowJump(i0, i1) ∧ F_0(i0, x) ∧ ¬F_0(i1, w)`. -/
def JumpPi4 : Formula :=
  let b := locVar 200
  neg (exList chartVars (andList [
    fVJumpCore 200,
    fSortedRel2 vI0 vI1 vBStar vACov vG0a vG0b vG1a vG1b vJmp0a vJmp0b (b 4) (b 5) (b 6) (b 7),
    fDegMap vI0 0 vBStar vACov vG0a vG0b vH0 vBD0 (b 4) (b 5) (b 6) (b 7),
    neg (fDegMap vI1 1 vBStar vACov vG0a vG0b vH0 vBD0 (b 4) (b 5) (b 6) (b 7))
  ]))

theorem jumpSigma4_inSigma4 : InSigma 4 JumpSigma4 := by
  apply inSigma_exList
  apply inSigma_lift
  apply inPi_andList
  intro φ hφ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl
  · exact inPi3_fVJumpCore 200
  · exact inPi_lift (inSigma2_fSortedRel2 ..)
  · exact inPi_lift (inSigma2_fDegMap ..)
  · exact inPi_lift (inSigma2_fDegMap ..)

theorem jumpPi4_inPi4 : InPi 4 JumpPi4 := by
  apply inPi_neg
  apply inSigma_exList
  apply inSigma_lift
  apply inPi_andList
  intro φ hφ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl
  · exact inPi3_fVJumpCore 200
  · exact inPi_lift (inSigma2_fSortedRel2 ..)
  · exact inPi_lift (inSigma2_fDegMap ..)
  · exact inPi_mono (inPi_neg (inSigma2_fDegMap ..))

/-- Extra jump-chain variables `54 .. 54 + (k - 1)` for `IterJump` / `ZeroJump`. -/
def chainLabels (k : Nat) : List Nat :=
  vI0 :: List.range' 54 k

/-- Uniform parameter-free Σ₄ formula for the `k`-th iterated Turing jump `w = x^(k)` (free vars `{0, 1}`). -/
def IterJumpSigma4 (k : Nat) : Formula :=
  let base := max 200 (100 + k)
  let b := locVar base
  let lbls := chainLabels k
  let lastLbl := lbls.getLast (by simp [lbls, chainLabels])
  exList (chartVars ++ List.range' 54 k) (andList [
    fVJumpCore base,
    fJumpChain base lbls,
    fDegMap vI0 0 vBStar vACov vG0a vG0b vH0 vBD0 (b 4) (b 5) (b 6) (b 7),
    fDegMap lastLbl 1 vBStar vACov vG0a vG0b vH0 vBD0 (b 4) (b 5) (b 6) (b 7)
  ])

/-- Uniform parameter-free Π₄ formula for the `k`-th iterated Turing jump `w = x^(k)` (free vars `{0, 1}`). -/
def IterJumpPi4 (k : Nat) : Formula :=
  let base := max 200 (100 + k)
  let b := locVar base
  let lbls := chainLabels k
  let lastLbl := lbls.getLast (by simp [lbls, chainLabels])
  neg (exList (chartVars ++ List.range' 54 k) (andList [
    fVJumpCore base,
    fJumpChain base lbls,
    fDegMap vI0 0 vBStar vACov vG0a vG0b vH0 vBD0 (b 4) (b 5) (b 6) (b 7),
    neg (fDegMap lastLbl 1 vBStar vACov vG0a vG0b vH0 vBD0 (b 4) (b 5) (b 6) (b 7))
  ]))

theorem iterJumpSigma4_inSigma4 (k : Nat) : InSigma 4 (IterJumpSigma4 k) := by
  apply inSigma_exList
  apply inSigma_lift
  apply inPi_andList
  intro φ hφ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl
  · exact inPi3_fVJumpCore _
  · exact inPi_lift (inSigma2_fJumpChain ..)
  · exact inPi_lift (inSigma2_fDegMap ..)
  · exact inPi_lift (inSigma2_fDegMap ..)

theorem iterJumpPi4_inPi4 (k : Nat) : InPi 4 (IterJumpPi4 k) := by
  apply inPi_neg
  apply inSigma_exList
  apply inSigma_lift
  apply inPi_andList
  intro φ hφ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl
  · exact inPi3_fVJumpCore _
  · exact inPi_lift (inSigma2_fJumpChain ..)
  · exact inPi_lift (inSigma2_fDegMap ..)
  · exact inPi_mono (inPi_neg (inSigma2_fDegMap ..))

/-- Uniform parameter-free Σ₄ singleton formula for `0^(k)` (free var `{0}` only; ZERO global rigidity!). -/
def ZeroJumpSigma4 (k : Nat) : Formula :=
  let base := max 200 (100 + k)
  let b := locVar base
  let lbls := chainLabels k
  let lastLbl := lbls.getLast (by simp [lbls, chainLabels])
  exList (chartVars ++ List.range' 54 k) (andList [
    fVJumpCore base,
    fJumpChain base lbls,
    fDegMap vI0 vODeg vBStar vACov vG0a vG0b vH0 vBD0 (b 4) (b 5) (b 6) (b 7),
    fDegMap lastLbl 0 vBStar vACov vG0a vG0b vH0 vBD0 (b 4) (b 5) (b 6) (b 7)
  ])

/-- Uniform parameter-free Π₄ singleton formula for `0^(k)` (free var `{0}` only; ZERO global rigidity!). -/
def ZeroJumpPi4 (k : Nat) : Formula :=
  let base := max 200 (100 + k)
  let b := locVar base
  let lbls := chainLabels k
  let lastLbl := lbls.getLast (by simp [lbls, chainLabels])
  neg (exList (chartVars ++ List.range' 54 k) (andList [
    fVJumpCore base,
    fJumpChain base lbls,
    fDegMap vI0 vODeg vBStar vACov vG0a vG0b vH0 vBD0 (b 4) (b 5) (b 6) (b 7),
    neg (fDegMap lastLbl 0 vBStar vACov vG0a vG0b vH0 vBD0 (b 4) (b 5) (b 6) (b 7))
  ]))

theorem zeroJumpSigma4_inSigma4 (k : Nat) : InSigma 4 (ZeroJumpSigma4 k) := by
  apply inSigma_exList
  apply inSigma_lift
  apply inPi_andList
  intro φ hφ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl
  · exact inPi3_fVJumpCore _
  · exact inPi_lift (inSigma2_fJumpChain ..)
  · exact inPi_lift (inSigma2_fDegMap ..)
  · exact inPi_lift (inSigma2_fDegMap ..)

theorem zeroJumpPi4_inPi4 (k : Nat) : InPi 4 (ZeroJumpPi4 k) := by
  apply inPi_neg
  apply inSigma_exList
  apply inSigma_lift
  apply inPi_andList
  intro φ hφ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl
  · exact inPi3_fVJumpCore _
  · exact inPi_lift (inSigma2_fJumpChain ..)
  · exact inPi_lift (inSigma2_fDegMap ..)
  · exact inPi_mono (inPi_neg (inSigma2_fDegMap ..))

/-! ### Part 5: Structural Parameter-Free Free-Variable Verification (`isFree`) -/

private theorem isFree_fEq {w x y : Nat} (h : isFree w (fEq x y) = true) :
    w = x ∨ w = y := by
  simp only [fEq, isFree_and_iff, isFree_le_iff] at h
  rcases h with (rfl | rfl) | (rfl | rfl) <;> simp

private theorem isFree_fLt {w x y : Nat} (h : isFree w (fLt x y) = true) :
    w = x ∨ w = y := by
  simp only [fLt, isFree_and_iff, isFree_neg_iff, isFree_le_iff] at h
  rcases h with (rfl | rfl) | (rfl | rfl) <;> simp

private theorem isFree_fInIdeal {w d p q : Nat} (h : isFree w (fInIdeal d p q) = true) :
    w = d ∨ w = p ∨ w = q := by
  simp only [fInIdeal, isFree_and_iff, isFree_le_iff] at h
  rcases h with (rfl | rfl) | (rfl | rfl) <;> simp

private theorem isFree_fJoin {w x y j u : Nat} (h : isFree w (fJoin x y j u) = true) :
    w = x ∨ w = y ∨ w = j := by
  simp only [fJoin, isFree_andList_iff] at h
  rcases h with ⟨φ, hφ, hw⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl
  · simp only [isFree_le_iff] at hw; rcases hw with rfl | rfl <;> simp
  · simp only [isFree_le_iff] at hw; rcases hw with rfl | rfl <;> simp
  · simp only [isFree_all_iff, isFree_imp_iff, isFree_and_iff, isFree_le_iff] at hw
    rcases hw with ⟨hne, ((rfl | rfl) | (rfl | rfl)) | (rfl | rfl)⟩ <;> first | exact absurd rfl hne | simp

private theorem isFree_fMeet {w x y d u : Nat} (h : isFree w (fMeet x y d u) = true) :
    w = x ∨ w = y ∨ w = d := by
  simp only [fMeet, isFree_andList_iff] at h
  rcases h with ⟨φ, hφ, hw⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl
  · simp only [isFree_le_iff] at hw; rcases hw with rfl | rfl <;> simp
  · simp only [isFree_le_iff] at hw; rcases hw with rfl | rfl <;> simp
  · simp only [isFree_all_iff, isFree_imp_iff, isFree_and_iff, isFree_le_iff] at hw
    rcases hw with ⟨hne, ((rfl | rfl) | (rfl | rfl)) | (rfl | rfl)⟩ <;> first | exact absurd rfl hne | simp

private theorem isFree_fSC {w t x u : Nat} (h : isFree w (fSC t x u) = true) :
    w = t ∨ w = x := by
  simp only [fSC, isFree_and_iff, isFree_all_iff, isFree_imp_iff, isFree_le_iff] at h
  rcases h with hlt | ⟨hne, hlt | (rfl | rfl)⟩
  · rcases isFree_fLt hlt with rfl | rfl <;> simp
  · rcases isFree_fLt hlt with rfl | rfl
    · exact absurd rfl hne
    · simp
  · exact absurd rfl hne
  · simp

private theorem isFree_fW {w t g1 g2 v u : Nat} (h : isFree w (fW t g1 g2 v u) = true) :
    w = t ∨ w = g1 ∨ w = g2 := by
  simp only [fW, isFree_ex_iff, isFree_andList_iff] at h
  rcases h with ⟨hnev, φ, hφ, hw⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl
  · simp only [isFree_neg_iff, isFree_le_iff] at hw
    rcases hw with rfl | rfl
    · exact absurd rfl hnev
    · simp
  · simp only [isFree_all_iff, isFree_imp_iff, isFree_and_iff, isFree_le_iff] at hw
    rcases hw with ⟨hneu, ((rfl | rfl) | (rfl | rfl)) | (rfl | rfl)⟩ <;>
      first | exact absurd rfl hneu | exact absurd rfl hnev | simp
  · simp only [isFree_all_iff, isFree_imp_iff, isFree_and_iff, isFree_le_iff] at hw
    rcases hw with ⟨hneu, ((rfl | rfl) | (rfl | rfl)) | (rfl | rfl)⟩ <;>
      first | exact absurd rfl hneu | exact absurd rfl hnev | simp

private theorem isFree_fRail {w x bStar aCov g1 g2 t v u : Nat}
    (h : isFree w (fRail x bStar aCov g1 g2 t v u) = true) :
    w = x ∨ w = bStar ∨ w = aCov ∨ w = g1 ∨ w = g2 := by
  simp only [fRail, isFree_ex_iff, isFree_andList_iff] at h
  rcases h with ⟨hnet, φ, hφ, hw⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl
  · simp only [isFree_le_iff] at hw; rcases hw with rfl | rfl <;> simp
  · simp only [isFree_le_iff] at hw; rcases hw with rfl | rfl
    · exact absurd rfl hnet
    · simp
  · simp only [isFree_neg_iff, isFree_le_iff] at hw; rcases hw with rfl | rfl
    · exact absurd rfl hnet
    · simp
  · rcases isFree_fW hw with rfl | rfl | rfl
    · exact absurd rfl hnet
    · simp
    · simp
  · rcases isFree_fSC hw with rfl | rfl
    · exact absurd rfl hnet
    · simp

private theorem isFree_fSortedRel2 {w x y bStar aCov g1a g1b g2a g2b w1 w2 j t v u : Nat}
    (h : isFree w (fSortedRel2 x y bStar aCov g1a g1b g2a g2b w1 w2 j t v u) = true) :
    w = x ∨ w = y ∨ w = bStar ∨ w = aCov ∨ w = g1a ∨ w = g1b ∨ w = g2a ∨ w = g2b ∨ w = w1 ∨ w = w2 := by
  simp only [fSortedRel2, isFree_andList_iff] at h
  rcases h with ⟨φ, hφ, hw⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl
  · rcases isFree_fRail hw with rfl | rfl | rfl | rfl | rfl <;> simp
  · rcases isFree_fRail hw with rfl | rfl | rfl | rfl | rfl <;> simp
  · simp only [isFree_ex_iff, isFree_andList_iff] at hw
    rcases hw with ⟨hnej, ψ, hψ, hw⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
    rcases hψ with rfl | rfl | rfl
    · rcases isFree_fJoin hw with rfl | rfl | rfl
      · simp
      · simp
      · exact absurd rfl hnej
    · simp only [isFree_le_iff] at hw; rcases hw with rfl | rfl
      · exact absurd rfl hnej
      · simp
    · rcases isFree_fW hw with rfl | rfl | rfl
      · exact absurd rfl hnej
      · simp
      · simp

private theorem isFree_fDegMap {w i d bStar aCov g0a g0b hC bDC j t v u : Nat}
    (h : isFree w (fDegMap i d bStar aCov g0a g0b hC bDC j t v u) = true) :
    w = i ∨ w = d ∨ w = bStar ∨ w = aCov ∨ w = g0a ∨ w = g0b ∨ w = hC ∨ w = bDC := by
  simp only [fDegMap, isFree_and_iff, isFree_ex_iff] at h
  rcases h with h1 | ⟨hnej, h2 | h3⟩
  · rcases isFree_fRail h1 with rfl | rfl | rfl | rfl | rfl <;> simp
  · rcases isFree_fJoin h2 with rfl | rfl | rfl <;> first | exact absurd rfl hnej | simp
  · rcases isFree_fMeet h3 with rfl | rfl | rfl <;> first | exact absurd rfl hnej | simp

private theorem isFree_fSep {w i o h1 h2 bU bG j1 m1 j2 u : Nat}
    (h : isFree w (fSep i o h1 h2 bU bG j1 m1 j2 u) = true) :
    w = i ∨ w = o ∨ w = h1 ∨ w = h2 ∨ w = bU ∨ w = bG := by
  simp only [fSep, isFree_exList_iff, isFree_andList_iff, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  rcases h with ⟨⟨h1', h2', h3'⟩, φ, hφ, hw⟩
  rcases hφ with rfl | rfl | rfl | rfl
  · rcases isFree_fJoin hw with rfl | rfl | rfl <;> first | exact absurd rfl h1' | simp
  · rcases isFree_fMeet hw with rfl | rfl | rfl <;> first | exact absurd rfl h1' | exact absurd rfl h2' | simp
  · rcases isFree_fJoin hw with rfl | rfl | rfl <;> first | exact absurd rfl h2' | exact absurd rfl h3' | simp
  · rcases isFree_fMeet hw with rfl | rfl | rfl <;> first | exact absurd rfl h3' | simp

private theorem isFree_fCOmegaRel {w v y z j m u : Nat}
    (h : isFree w (fCOmegaRel v y z j m u) = true) :
    w = v ∨ w = y := by
  simp only [fCOmegaRel, isFree_and_iff, isFree_le_iff, isFree_allList_iff, isFree_imp_iff,
    isFree_or_iff, isFree_ex_iff, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  rcases h with (rfl | rfl) | ⟨⟨hnez, hnej⟩, ((rfl | rfl) | hjn) | (heq | ⟨hnem, hlt1 | hlt2⟩)⟩
  · simp
  · simp
  · simp
  · exact absurd rfl hnez
  · rcases isFree_fJoin hjn with rfl | rfl | rfl
    · exact absurd rfl hnez
    · simp
    · exact absurd rfl hnej
  · rcases isFree_fEq heq with rfl | rfl
    · exact absurd rfl hnej
    · exact absurd rfl hnez
  · rcases isFree_fLt hlt1 with rfl | rfl
    · exact absurd rfl hnez
    · exact absurd rfl hnem
  · rcases isFree_fLt hlt2 with rfl | rfl
    · exact absurd rfl hnem
    · exact absurd rfl hnej

private theorem isFree_fVJumpCore {base w : Nat} (h : isFree w (fVJumpCore base) = true) :
    w ∈ chartVars := by
  have hmem : ∀ n, 10 ≤ n → n < 54 → n ∈ chartVars := by
    intro n h1 h2; unfold chartVars; rw [List.mem_range']; exact ⟨n - 10, by omega, by omega⟩
  simp only [fVJumpCore, isFree_andList_iff] at h
  rcases h with ⟨φ, hφ, hw⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- fIsLeast
    simp only [fIsLeast, isFree_all_iff, isFree_le_iff] at hw
    rcases hw with ⟨hne, rfl | rfl⟩
    · exact hmem _ (by decide) (by decide)
    · exact absurd rfl hne
  · -- fOmitterValid
    simp only [fOmitterValid, isFree_and_iff, isFree_all_iff, isFree_imp_iff, isFree_ex_iff,
      isFree_neg_iff, isFree_le_iff, isFree_allList_iff, isFree_andList_iff,
      List.mem_cons, List.not_mem_nil, or_false, not_or] at hw
    rcases hw with ⟨hn, h1 | ⟨ho, h2 | (rfl | rfl)⟩⟩ | ⟨⟨hn, hm, ho⟩, ⟨ψ, hψ, h3⟩ | (rfl | rfl)⟩
    · rcases isFree_fRail h1 with rfl | rfl | rfl | rfl | rfl <;>
        first | exact absurd rfl hn | exact hmem _ (by decide) (by decide)
    · rcases isFree_fSep h2 with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact absurd rfl hn | exact absurd rfl ho | exact hmem _ (by decide) (by decide)
    · exact absurd rfl hn
    · exact absurd rfl ho
    · rcases hψ with rfl | rfl | rfl | rfl
      · rcases isFree_fRail h3 with rfl | rfl | rfl | rfl | rfl <;>
          first | exact absurd rfl hn | exact hmem _ (by decide) (by decide)
      · rcases isFree_fRail h3 with rfl | rfl | rfl | rfl | rfl <;>
          first | exact absurd rfl hm | exact hmem _ (by decide) (by decide)
      · rcases isFree_fSep h3 with rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact absurd rfl hn | exact absurd rfl ho | exact hmem _ (by decide) (by decide)
      · simp only [isFree_neg_iff] at h3
        rcases isFree_fEq h3 with rfl | rfl
        · exact absurd rfl hm
        · exact absurd rfl hn
    · exact absurd rfl hm
    · exact absurd rfl ho
  · -- fExactPairInduction
    simp only [fExactPairInduction, isFree_neg_iff, isFree_exList_iff, isFree_andList_iff,
      List.mem_cons, List.not_mem_nil, or_false, not_or] at hw
    rcases hw with ⟨⟨hp, hq, hn⟩, ψ, hψ, hw⟩
    rcases hψ with rfl | rfl | rfl | rfl
    · rcases isFree_fRail hw with rfl | rfl | rfl | rfl | rfl <;>
        first | exact absurd rfl hn | exact hmem _ (by decide) (by decide)
    · rcases isFree_fInIdeal hw with rfl | rfl | rfl <;>
        first | exact absurd rfl hp | exact absurd rfl hq | exact hmem _ (by decide) (by decide)
    · simp only [isFree_neg_iff] at hw
      rcases isFree_fInIdeal hw with rfl | rfl | rfl <;>
        first | exact absurd rfl hn | exact absurd rfl hp | exact absurd rfl hq
    · simp only [isFree_allList_iff, isFree_imp_iff, isFree_andList_iff,
        List.mem_cons, List.not_mem_nil, or_false, not_or] at hw
      rcases hw with ⟨⟨ha, hb⟩, ⟨χ, hχ, h1⟩ | h2⟩
      · rcases hχ with rfl | rfl | rfl | rfl
        · rcases isFree_fRail h1 with rfl | rfl | rfl | rfl | rfl <;>
            first | exact absurd rfl ha | exact hmem _ (by decide) (by decide)
        · rcases isFree_fRail h1 with rfl | rfl | rfl | rfl | rfl <;>
            first | exact absurd rfl hb | exact hmem _ (by decide) (by decide)
        · rcases isFree_fSortedRel2 h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            first | exact absurd rfl ha | exact absurd rfl hb | exact hmem _ (by decide) (by decide)
        · rcases isFree_fInIdeal h1 with rfl | rfl | rfl <;>
            first | exact absurd rfl ha | exact absurd rfl hp | exact absurd rfl hq
      · rcases isFree_fInIdeal h2 with rfl | rfl | rfl <;>
          first | exact absurd rfl hb | exact absurd rfl hp | exact absurd rfl hq
  · -- fTargetJumpIdeal 0, 1, 2
    all_goals
      simp only [fTargetJumpIdeal, isFree_allList_iff, isFree_imp_iff, isFree_andList_iff,
        List.mem_cons, List.not_mem_nil, or_false, not_or] at hw
      rcases hw with ⟨⟨h0, h1, h2, h3⟩, ⟨ψ, hψ, hw⟩ | hw⟩
      · rcases hψ with rfl | rfl | rfl | rfl
        · rcases isFree_fInIdeal hw with rfl | rfl | rfl <;>
            first | exact absurd rfl h0 | exact hmem _ (by decide) (by decide)
        · rcases isFree_fJoin hw with rfl | rfl | rfl <;>
            first | exact absurd rfl h0 | exact absurd rfl h1 | exact absurd rfl h2
        · rcases isFree_fLt hw with rfl | rfl <;>
            first | exact absurd rfl h2 | exact absurd rfl h3
        · rcases isFree_fCOmegaRel hw with rfl | rfl <;>
            first | exact absurd rfl h0 | exact absurd rfl h3
      · rcases isFree_fInIdeal hw with rfl | rfl | rfl <;>
          first | exact absurd rfl h1 | exact hmem _ (by decide) (by decide)
  · -- fTargetJumpIdeal 1
    simp only [fTargetJumpIdeal, isFree_allList_iff, isFree_imp_iff, isFree_andList_iff,
      List.mem_cons, List.not_mem_nil, or_false, not_or] at hw
    rcases hw with ⟨⟨h0, h1, h2, h3⟩, ⟨ψ, hψ, hw⟩ | hw⟩
    · rcases hψ with rfl | rfl | rfl | rfl
      · rcases isFree_fInIdeal hw with rfl | rfl | rfl <;>
          first | exact absurd rfl h0 | exact hmem _ (by decide) (by decide)
      · rcases isFree_fJoin hw with rfl | rfl | rfl <;>
          first | exact absurd rfl h0 | exact absurd rfl h1 | exact absurd rfl h2
      · rcases isFree_fLt hw with rfl | rfl <;>
          first | exact absurd rfl h2 | exact absurd rfl h3
      · rcases isFree_fCOmegaRel hw with rfl | rfl <;>
          first | exact absurd rfl h0 | exact absurd rfl h3
    · rcases isFree_fInIdeal hw with rfl | rfl | rfl <;>
        first | exact absurd rfl h1 | exact hmem _ (by decide) (by decide)
  · -- fTargetJumpIdeal 2
    simp only [fTargetJumpIdeal, isFree_allList_iff, isFree_imp_iff, isFree_andList_iff,
      List.mem_cons, List.not_mem_nil, or_false, not_or] at hw
    rcases hw with ⟨⟨h0, h1, h2, h3⟩, ⟨ψ, hψ, hw⟩ | hw⟩
    · rcases hψ with rfl | rfl | rfl | rfl
      · rcases isFree_fInIdeal hw with rfl | rfl | rfl <;>
          first | exact absurd rfl h0 | exact hmem _ (by decide) (by decide)
      · rcases isFree_fJoin hw with rfl | rfl | rfl <;>
          first | exact absurd rfl h0 | exact absurd rfl h1 | exact absurd rfl h2
      · rcases isFree_fLt hw with rfl | rfl <;>
          first | exact absurd rfl h2 | exact absurd rfl h3
      · rcases isFree_fCOmegaRel hw with rfl | rfl <;>
          first | exact absurd rfl h0 | exact absurd rfl h3
    · rcases isFree_fInIdeal hw with rfl | rfl | rfl <;>
        first | exact absurd rfl h1 | exact hmem _ (by decide) (by decide)
  · -- fChartIso 0
    simp only [fChartIso, isFree_andList_iff, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with ⟨ψ, hψ, hw⟩
    rcases hψ with rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [isFree_all_iff, isFree_imp_iff, isFree_ex_iff] at hw
      rcases hw with ⟨hi, h1 | ⟨hd, h2⟩⟩
      · rcases isFree_fRail h1 with rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hi | exact hmem _ (by decide) (by decide)
      · rcases isFree_fDegMap h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hi | exact absurd rfl hd | exact hmem _ (by decide) (by decide)
    · simp only [isFree_allList_iff, isFree_imp_iff, isFree_and_iff, List.mem_cons, List.not_mem_nil, or_false, not_or] at hw
      rcases hw with ⟨⟨hi, hd, hd'⟩, (h1 | h2) | h3⟩
      · rcases isFree_fDegMap h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hi | exact absurd rfl hd | exact hmem _ (by decide) (by decide)
      · rcases isFree_fDegMap h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hi | exact absurd rfl hd' | exact hmem _ (by decide) (by decide)
      · rcases isFree_fEq h3 with rfl | rfl <;> first | exact absurd rfl hd | exact absurd rfl hd'
    · simp only [isFree_allList_iff, isFree_imp_iff, List.mem_cons, List.not_mem_nil, or_false, not_or] at hw
      rcases hw with ⟨⟨hi, hd⟩, h1 | h2⟩
      · rcases isFree_fDegMap h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hi | exact absurd rfl hd | exact hmem _ (by decide) (by decide)
      · rcases isFree_fInIdeal h2 with rfl | rfl | rfl <;> first | exact absurd rfl hd | exact hmem _ (by decide) (by decide)
    · simp only [isFree_all_iff, isFree_imp_iff, isFree_ex_iff] at hw
      rcases hw with ⟨hd, h1 | ⟨hi, h2⟩⟩
      · rcases isFree_fInIdeal h1 with rfl | rfl | rfl <;> first | exact absurd rfl hd | exact hmem _ (by decide) (by decide)
      · rcases isFree_fDegMap h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hi | exact absurd rfl hd | exact hmem _ (by decide) (by decide)
    · simp only [isFree_allList_iff, isFree_imp_iff, isFree_andList_iff, List.mem_cons, List.not_mem_nil, or_false, not_or] at hw
      rcases hw with ⟨⟨hi, hi', hd, hd'⟩, ⟨χ, hχ, h1⟩ | h2⟩
      · rcases hχ with rfl | rfl | rfl
        · rcases isFree_fDegMap h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hi | exact absurd rfl hd | exact hmem _ (by decide) (by decide)
        · rcases isFree_fDegMap h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hi' | exact absurd rfl hd' | exact hmem _ (by decide) (by decide)
        · simp only [isFree_le_iff] at h1; rcases h1 with rfl | rfl <;> first | exact absurd rfl hd | exact absurd rfl hd'
      · rcases isFree_fSortedRel2 h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hi | exact absurd rfl hi' | exact hmem _ (by decide) (by decide)
    · simp only [isFree_allList_iff, isFree_imp_iff, isFree_andList_iff, isFree_le_iff, List.mem_cons, List.not_mem_nil, or_false, not_or] at hw
      rcases hw with ⟨⟨hi, hi', hd, hd'⟩, ⟨χ, hχ, h1⟩ | (rfl | rfl)⟩
      · rcases hχ with rfl | rfl | rfl
        · rcases isFree_fDegMap h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hi | exact absurd rfl hd | exact hmem _ (by decide) (by decide)
        · rcases isFree_fDegMap h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hi' | exact absurd rfl hd' | exact hmem _ (by decide) (by decide)
        · rcases isFree_fSortedRel2 h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hi | exact absurd rfl hi' | exact hmem _ (by decide) (by decide)
      · exact absurd rfl hd
      · exact absurd rfl hd'
  · -- fChartIso 1
    simp only [fChartIso, isFree_andList_iff, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with ⟨ψ, hψ, hw⟩
    rcases hψ with rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [isFree_all_iff, isFree_imp_iff, isFree_ex_iff] at hw
      rcases hw with ⟨hi, h1 | ⟨hd, h2⟩⟩
      · rcases isFree_fRail h1 with rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hi | exact hmem _ (by decide) (by decide)
      · rcases isFree_fDegMap h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hi | exact absurd rfl hd | exact hmem _ (by decide) (by decide)
    · simp only [isFree_allList_iff, isFree_imp_iff, isFree_and_iff, List.mem_cons, List.not_mem_nil, or_false, not_or] at hw
      rcases hw with ⟨⟨hi, hd, hd'⟩, (h1 | h2) | h3⟩
      · rcases isFree_fDegMap h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hi | exact absurd rfl hd | exact hmem _ (by decide) (by decide)
      · rcases isFree_fDegMap h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hi | exact absurd rfl hd' | exact hmem _ (by decide) (by decide)
      · rcases isFree_fEq h3 with rfl | rfl <;> first | exact absurd rfl hd | exact absurd rfl hd'
    · simp only [isFree_allList_iff, isFree_imp_iff, List.mem_cons, List.not_mem_nil, or_false, not_or] at hw
      rcases hw with ⟨⟨hi, hd⟩, h1 | h2⟩
      · rcases isFree_fDegMap h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hi | exact absurd rfl hd | exact hmem _ (by decide) (by decide)
      · rcases isFree_fInIdeal h2 with rfl | rfl | rfl <;> first | exact absurd rfl hd | exact hmem _ (by decide) (by decide)
    · simp only [isFree_all_iff, isFree_imp_iff, isFree_ex_iff] at hw
      rcases hw with ⟨hd, h1 | ⟨hi, h2⟩⟩
      · rcases isFree_fInIdeal h1 with rfl | rfl | rfl <;> first | exact absurd rfl hd | exact hmem _ (by decide) (by decide)
      · rcases isFree_fDegMap h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hi | exact absurd rfl hd | exact hmem _ (by decide) (by decide)
    · simp only [isFree_allList_iff, isFree_imp_iff, isFree_andList_iff, List.mem_cons, List.not_mem_nil, or_false, not_or] at hw
      rcases hw with ⟨⟨hi, hi', hd, hd'⟩, ⟨χ, hχ, h1⟩ | h2⟩
      · rcases hχ with rfl | rfl | rfl
        · rcases isFree_fDegMap h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hi | exact absurd rfl hd | exact hmem _ (by decide) (by decide)
        · rcases isFree_fDegMap h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hi' | exact absurd rfl hd' | exact hmem _ (by decide) (by decide)
        · simp only [isFree_le_iff] at h1; rcases h1 with rfl | rfl <;> first | exact absurd rfl hd | exact absurd rfl hd'
      · rcases isFree_fSortedRel2 h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hi | exact absurd rfl hi' | exact hmem _ (by decide) (by decide)
    · simp only [isFree_allList_iff, isFree_imp_iff, isFree_andList_iff, isFree_le_iff, List.mem_cons, List.not_mem_nil, or_false, not_or] at hw
      rcases hw with ⟨⟨hi, hi', hd, hd'⟩, ⟨χ, hχ, h1⟩ | (rfl | rfl)⟩
      · rcases hχ with rfl | rfl | rfl
        · rcases isFree_fDegMap h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hi | exact absurd rfl hd | exact hmem _ (by decide) (by decide)
        · rcases isFree_fDegMap h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hi' | exact absurd rfl hd' | exact hmem _ (by decide) (by decide)
        · rcases isFree_fSortedRel2 h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hi | exact absurd rfl hi' | exact hmem _ (by decide) (by decide)
      · exact absurd rfl hd
      · exact absurd rfl hd'
  · -- fChartIso 2
    simp only [fChartIso, isFree_andList_iff, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with ⟨ψ, hψ, hw⟩
    rcases hψ with rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [isFree_all_iff, isFree_imp_iff, isFree_ex_iff] at hw
      rcases hw with ⟨hi, h1 | ⟨hd, h2⟩⟩
      · rcases isFree_fRail h1 with rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hi | exact hmem _ (by decide) (by decide)
      · rcases isFree_fDegMap h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hi | exact absurd rfl hd | exact hmem _ (by decide) (by decide)
    · simp only [isFree_allList_iff, isFree_imp_iff, isFree_and_iff, List.mem_cons, List.not_mem_nil, or_false, not_or] at hw
      rcases hw with ⟨⟨hi, hd, hd'⟩, (h1 | h2) | h3⟩
      · rcases isFree_fDegMap h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hi | exact absurd rfl hd | exact hmem _ (by decide) (by decide)
      · rcases isFree_fDegMap h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hi | exact absurd rfl hd' | exact hmem _ (by decide) (by decide)
      · rcases isFree_fEq h3 with rfl | rfl <;> first | exact absurd rfl hd | exact absurd rfl hd'
    · simp only [isFree_allList_iff, isFree_imp_iff, List.mem_cons, List.not_mem_nil, or_false, not_or] at hw
      rcases hw with ⟨⟨hi, hd⟩, h1 | h2⟩
      · rcases isFree_fDegMap h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hi | exact absurd rfl hd | exact hmem _ (by decide) (by decide)
      · rcases isFree_fInIdeal h2 with rfl | rfl | rfl <;> first | exact absurd rfl hd | exact hmem _ (by decide) (by decide)
    · simp only [isFree_all_iff, isFree_imp_iff, isFree_ex_iff] at hw
      rcases hw with ⟨hd, h1 | ⟨hi, h2⟩⟩
      · rcases isFree_fInIdeal h1 with rfl | rfl | rfl <;> first | exact absurd rfl hd | exact hmem _ (by decide) (by decide)
      · rcases isFree_fDegMap h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hi | exact absurd rfl hd | exact hmem _ (by decide) (by decide)
    · simp only [isFree_allList_iff, isFree_imp_iff, isFree_andList_iff, List.mem_cons, List.not_mem_nil, or_false, not_or] at hw
      rcases hw with ⟨⟨hi, hi', hd, hd'⟩, ⟨χ, hχ, h1⟩ | h2⟩
      · rcases hχ with rfl | rfl | rfl
        · rcases isFree_fDegMap h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hi | exact absurd rfl hd | exact hmem _ (by decide) (by decide)
        · rcases isFree_fDegMap h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hi' | exact absurd rfl hd' | exact hmem _ (by decide) (by decide)
        · simp only [isFree_le_iff] at h1; rcases h1 with rfl | rfl <;> first | exact absurd rfl hd | exact absurd rfl hd'
      · rcases isFree_fSortedRel2 h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hi | exact absurd rfl hi' | exact hmem _ (by decide) (by decide)
    · simp only [isFree_allList_iff, isFree_imp_iff, isFree_andList_iff, isFree_le_iff, List.mem_cons, List.not_mem_nil, or_false, not_or] at hw
      rcases hw with ⟨⟨hi, hi', hd, hd'⟩, ⟨χ, hχ, h1⟩ | (rfl | rfl)⟩
      · rcases hχ with rfl | rfl | rfl
        · rcases isFree_fDegMap h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hi | exact absurd rfl hd | exact hmem _ (by decide) (by decide)
        · rcases isFree_fDegMap h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hi' | exact absurd rfl hd' | exact hmem _ (by decide) (by decide)
        · rcases isFree_fSortedRel2 h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hi | exact absurd rfl hi' | exact hmem _ (by decide) (by decide)
      · exact absurd rfl hd
      · exact absurd rfl hd'
  · -- fCopyExt 01
    simp only [fCopyExt, isFree_andList_iff, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with ⟨ψ, hψ, hw⟩
    rcases hψ with rfl | rfl | rfl
    · simp only [isFree_all_iff, isFree_imp_iff] at hw
      rcases hw with ⟨hd, h1 | h2⟩
      · rcases isFree_fInIdeal h1 with rfl | rfl | rfl <;> first | exact absurd rfl hd | exact hmem _ (by decide) (by decide)
      · rcases isFree_fInIdeal h2 with rfl | rfl | rfl <;> first | exact absurd rfl hd | exact hmem _ (by decide) (by decide)
    · simp only [isFree_all_iff, isFree_imp_iff, isFree_ex_iff] at hw
      rcases hw with ⟨hi, h1 | ⟨hk, h2⟩⟩
      · rcases isFree_fRail h1 with rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hi | exact hmem _ (by decide) (by decide)
      · rcases isFree_fSortedRel2 h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hi | exact absurd rfl hk | exact hmem _ (by decide) (by decide)
    · simp only [isFree_allList_iff, isFree_imp_iff, isFree_andList_iff, List.mem_cons, List.not_mem_nil, or_false, not_or] at hw
      rcases hw with ⟨⟨hi, hk, hd, he⟩, ⟨χ, hχ, h1⟩ | h2⟩
      · rcases hχ with rfl | rfl | rfl
        · rcases isFree_fSortedRel2 h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hi | exact absurd rfl hk | exact hmem _ (by decide) (by decide)
        · rcases isFree_fDegMap h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hi | exact absurd rfl hd | exact hmem _ (by decide) (by decide)
        · rcases isFree_fDegMap h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hk | exact absurd rfl he | exact hmem _ (by decide) (by decide)
      · rcases isFree_fEq h2 with rfl | rfl <;> first | exact absurd rfl hd | exact absurd rfl he
  · -- fCopyExt 12
    simp only [fCopyExt, isFree_andList_iff, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with ⟨ψ, hψ, hw⟩
    rcases hψ with rfl | rfl | rfl
    · simp only [isFree_all_iff, isFree_imp_iff] at hw
      rcases hw with ⟨hd, h1 | h2⟩
      · rcases isFree_fInIdeal h1 with rfl | rfl | rfl <;> first | exact absurd rfl hd | exact hmem _ (by decide) (by decide)
      · rcases isFree_fInIdeal h2 with rfl | rfl | rfl <;> first | exact absurd rfl hd | exact hmem _ (by decide) (by decide)
    · simp only [isFree_all_iff, isFree_imp_iff, isFree_ex_iff] at hw
      rcases hw with ⟨hi, h1 | ⟨hk, h2⟩⟩
      · rcases isFree_fRail h1 with rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hi | exact hmem _ (by decide) (by decide)
      · rcases isFree_fSortedRel2 h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hi | exact absurd rfl hk | exact hmem _ (by decide) (by decide)
    · simp only [isFree_allList_iff, isFree_imp_iff, isFree_andList_iff, List.mem_cons, List.not_mem_nil, or_false, not_or] at hw
      rcases hw with ⟨⟨hi, hk, hd, he⟩, ⟨χ, hχ, h1⟩ | h2⟩
      · rcases hχ with rfl | rfl | rfl
        · rcases isFree_fSortedRel2 h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hi | exact absurd rfl hk | exact hmem _ (by decide) (by decide)
        · rcases isFree_fDegMap h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hi | exact absurd rfl hd | exact hmem _ (by decide) (by decide)
        · rcases isFree_fDegMap h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hk | exact absurd rfl he | exact hmem _ (by decide) (by decide)
      · rcases isFree_fEq h2 with rfl | rfl <;> first | exact absurd rfl hd | exact absurd rfl he
  · -- fTableComplete
    simp only [fTableComplete, isFree_and_iff, isFree_allList_iff, isFree_neg_iff,
      isFree_imp_iff, isFree_or_iff, List.mem_cons, List.not_mem_nil, or_false, not_or] at hw
    rcases hw with ⟨⟨ha, hb⟩, h1 | h2⟩ | ⟨⟨ha, hb⟩, (h1 | h2) | (h3 | h4)⟩
    · rcases isFree_fSortedRel2 h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl ha | exact absurd rfl hb | exact hmem _ (by decide) (by decide)
    · rcases isFree_fSortedRel2 h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl ha | exact absurd rfl hb | exact hmem _ (by decide) (by decide)
    · rcases isFree_fRail h1 with rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl ha | exact hmem _ (by decide) (by decide)
    · rcases isFree_fRail h2 with rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hb | exact hmem _ (by decide) (by decide)
    · rcases isFree_fSortedRel2 h3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl ha | exact absurd rfl hb | exact hmem _ (by decide) (by decide)
    · rcases isFree_fSortedRel2 h4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl ha | exact absurd rfl hb | exact hmem _ (by decide) (by decide)
  · -- fArithExclusion
    simp only [fArithExclusion, isFree_allList_iff, isFree_imp_iff, isFree_and_iff, isFree_neg_iff,
      List.mem_cons, List.not_mem_nil, or_false, not_or] at hw
    rcases hw with ⟨⟨he, hn⟩, (h1 | h2) | h3⟩
    · rcases isFree_fRail h1 with rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl he | exact hmem _ (by decide) (by decide)
    · rcases isFree_fRail h2 with rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hn | exact hmem _ (by decide) (by decide)
    · rcases isFree_fSortedRel2 h3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl he | exact absurd rfl hn | exact hmem _ (by decide) (by decide)

private theorem isFree_fJumpChain {base w : Nat} {lbls : List Nat}
    (h : isFree w (fJumpChain base lbls) = true) :
    w ∈ lbls ∨ w ∈ chartVars := by
  have hmem : ∀ n, 10 ≤ n → n < 54 → n ∈ chartVars := by
    intro n h1 h2; unfold chartVars; rw [List.mem_range']; exact ⟨n - 10, by omega, by omega⟩
  induction lbls with
  | nil => simp [fJumpChain, isFree_top_false] at h
  | cons a rest ih =>
    cases rest with
    | nil => simp [fJumpChain, isFree_top_false] at h
    | cons b rest' =>
      simp only [fJumpChain, isFree_and_iff] at h
      rcases h with h1 | h2
      · rcases isFree_fSortedRel2 h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl (by simp)
        · exact Or.inl (by simp)
        · exact Or.inr (hmem _ (by decide) (by decide))
        · exact Or.inr (hmem _ (by decide) (by decide))
        · exact Or.inr (hmem _ (by decide) (by decide))
        · exact Or.inr (hmem _ (by decide) (by decide))
        · exact Or.inr (hmem _ (by decide) (by decide))
        · exact Or.inr (hmem _ (by decide) (by decide))
        · exact Or.inr (hmem _ (by decide) (by decide))
        · exact Or.inr (hmem _ (by decide) (by decide))
      · rcases ih h2 with hmem' | hc
        · exact Or.inl (List.mem_cons_of_mem a hmem')
        · exact Or.inr hc

private theorem mem_chartVars_of_bounds {n : Nat} (h1 : 10 ≤ n) (h2 : n < 54) :
    n ∈ chartVars := by
  unfold chartVars; rw [List.mem_range']; exact ⟨n - 10, by omega, by omega⟩

theorem jumpSigma4_free_vars (v : Nat) (hv : isFree v JumpSigma4 = true) :
    v = 0 ∨ v = 1 := by
  simp only [JumpSigma4, isFree_exList_iff, isFree_andList_iff,
    List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with ⟨hnot, φ, hφ, hw⟩
  rcases hφ with rfl | rfl | rfl | rfl
  · exact absurd (isFree_fVJumpCore hw) hnot
  · rcases isFree_fSortedRel2 hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact absurd (mem_chartVars_of_bounds (by decide) (by decide)) hnot
  · rcases isFree_fDegMap hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact Or.inl rfl | exact absurd (mem_chartVars_of_bounds (by decide) (by decide)) hnot
  · rcases isFree_fDegMap hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact Or.inr rfl | exact absurd (mem_chartVars_of_bounds (by decide) (by decide)) hnot

theorem jumpPi4_free_vars (v : Nat) (hv : isFree v JumpPi4 = true) :
    v = 0 ∨ v = 1 := by
  simp only [JumpPi4, isFree_neg_iff, isFree_exList_iff, isFree_andList_iff,
    List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with ⟨hnot, φ, hφ, hw⟩
  rcases hφ with rfl | rfl | rfl | rfl
  · exact absurd (isFree_fVJumpCore hw) hnot
  · rcases isFree_fSortedRel2 hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact absurd (mem_chartVars_of_bounds (by decide) (by decide)) hnot
  · rcases isFree_fDegMap hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact Or.inl rfl | exact absurd (mem_chartVars_of_bounds (by decide) (by decide)) hnot
  · simp only [isFree_neg_iff] at hw
    rcases isFree_fDegMap hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact Or.inr rfl | exact absurd (mem_chartVars_of_bounds (by decide) (by decide)) hnot

private theorem chainLabels_subset {k v : Nat} (h : v ∈ chainLabels k) :
    v ∈ chartVars ++ List.range' 54 k := by
  simp only [chainLabels, List.mem_cons, List.mem_append] at h ⊢
  rcases h with rfl | hr
  · exact Or.inl (mem_chartVars_of_bounds (by decide) (by decide))
  · exact Or.inr hr

theorem iterJumpSigma4_free_vars (k v : Nat) (hv : isFree v (IterJumpSigma4 k) = true) :
    v = 0 ∨ v = 1 := by
  simp only [IterJumpSigma4, isFree_exList_iff, isFree_andList_iff,
    List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with ⟨hnot, φ, hφ, hw⟩
  rcases hφ with rfl | rfl | rfl | rfl
  · exact absurd (List.mem_append_left _ (isFree_fVJumpCore hw)) hnot
  · rcases isFree_fJumpChain hw with hl | hc
    · exact absurd (chainLabels_subset hl) hnot
    · exact absurd (List.mem_append_left _ hc) hnot
  · rcases isFree_fDegMap hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact Or.inl rfl | exact absurd (List.mem_append_left _ (mem_chartVars_of_bounds (by decide) (by decide))) hnot
  · rcases isFree_fDegMap hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (chainLabels_subset (List.getLast_mem _)) hnot
    · exact Or.inr rfl
    all_goals exact absurd (List.mem_append_left _ (mem_chartVars_of_bounds (by decide) (by decide))) hnot

theorem iterJumpPi4_free_vars (k v : Nat) (hv : isFree v (IterJumpPi4 k) = true) :
    v = 0 ∨ v = 1 := by
  simp only [IterJumpPi4, isFree_neg_iff, isFree_exList_iff, isFree_andList_iff,
    List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with ⟨hnot, φ, hφ, hw⟩
  rcases hφ with rfl | rfl | rfl | rfl
  · exact absurd (List.mem_append_left _ (isFree_fVJumpCore hw)) hnot
  · rcases isFree_fJumpChain hw with hl | hc
    · exact absurd (chainLabels_subset hl) hnot
    · exact absurd (List.mem_append_left _ hc) hnot
  · rcases isFree_fDegMap hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact Or.inl rfl | exact absurd (List.mem_append_left _ (mem_chartVars_of_bounds (by decide) (by decide))) hnot
  · simp only [isFree_neg_iff] at hw
    rcases isFree_fDegMap hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (chainLabels_subset (List.getLast_mem _)) hnot
    · exact Or.inr rfl
    all_goals exact absurd (List.mem_append_left _ (mem_chartVars_of_bounds (by decide) (by decide))) hnot

theorem zeroJumpSigma4_free_vars (k v : Nat) (hv : isFree v (ZeroJumpSigma4 k) = true) :
    v = 0 := by
  simp only [ZeroJumpSigma4, isFree_exList_iff, isFree_andList_iff,
    List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with ⟨hnot, φ, hφ, hw⟩
  rcases hφ with rfl | rfl | rfl | rfl
  · exact absurd (List.mem_append_left _ (isFree_fVJumpCore hw)) hnot
  · rcases isFree_fJumpChain hw with hl | hc
    · exact absurd (chainLabels_subset hl) hnot
    · exact absurd (List.mem_append_left _ hc) hnot
  · rcases isFree_fDegMap hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact absurd (List.mem_append_left _ (mem_chartVars_of_bounds (by decide) (by decide))) hnot
  · rcases isFree_fDegMap hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (chainLabels_subset (List.getLast_mem _)) hnot
    · exact rfl
    all_goals exact absurd (List.mem_append_left _ (mem_chartVars_of_bounds (by decide) (by decide))) hnot

theorem zeroJumpPi4_free_vars (k v : Nat) (hv : isFree v (ZeroJumpPi4 k) = true) :
    v = 0 := by
  simp only [ZeroJumpPi4, isFree_neg_iff, isFree_exList_iff, isFree_andList_iff,
    List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with ⟨hnot, φ, hφ, hw⟩
  rcases hφ with rfl | rfl | rfl | rfl
  · exact absurd (List.mem_append_left _ (isFree_fVJumpCore hw)) hnot
  · rcases isFree_fJumpChain hw with hl | hc
    · exact absurd (chainLabels_subset hl) hnot
    · exact absurd (List.mem_append_left _ hc) hnot
  · rcases isFree_fDegMap hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact absurd (List.mem_append_left _ (mem_chartVars_of_bounds (by decide) (by decide))) hnot
  · simp only [isFree_neg_iff] at hw
    rcases isFree_fDegMap hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (chainLabels_subset (List.getLast_mem _)) hnot
    · exact rfl
    all_goals exact absurd (List.mem_append_left _ (mem_chartVars_of_bounds (by decide) (by decide))) hnot

end TuringDelta4
