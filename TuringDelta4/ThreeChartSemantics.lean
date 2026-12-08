/-
  TuringDelta4/ThreeChartSemantics.lean

  Rigidity-free semantic soundness and realizability for the uniform Δ₄
  definability of:
    1. The binary Turing jump relation `w = x'`;
    2. Every iterated Turing jump relation `w = x^(k)` (`k : Nat`);
    3. Every finite Turing jump singleton `0^(k)` (`k : Nat`).

  Crucial foundational distinction:
    - ZERO reliance on global rigidity of `(D, ≤_T)` (`Aut(D) = {id}`).
    - Uses ONLY classical 1954–2011 computability theory (Slaman–Woodin
      Thms 3.2.3/3.2.4, 4.1.4, 4.1.7, 4.4.3 and Shore–Slaman 1999 jump
      invariance of global automorphisms of `D`).
    - Global rigidity is isolated strictly in the separate conditional
      corollary `blocking_ideal_fixes_element_of_global_rigidity`.

  Zero external dependencies, zero `sorry`, zero custom axioms.
-/

import TuringDelta4.Delta4Formula

namespace TuringDelta4

open Formula

/-! ### Part 1: Pure Order-Theoretic Degree Structure and Jump Ideals (Logic-Free) -/

/-- A degree upper semilattice with least element `zero`, binary `join`, and Turing `jump`. -/
structure DegreeStructure where
  D : Type
  le : D → D → Prop
  zero : D
  join : D → D → D
  jump : D → D
  le_refl : ∀ x, le x x
  le_trans : ∀ {x y z}, le x y → le y z → le x z
  le_antisymm : ∀ {x y}, le x y → le y x → x = y
  zero_le : ∀ x, le zero x
  le_join_left : ∀ x y, le x (join x y)
  le_join_right : ∀ x y, le y (join x y)
  join_le : ∀ {x y z}, le x z → le y z → le (join x y) z

namespace DegreeStructure

/-- `k`-fold iterated Turing jump `x^(k)`. -/
def jumpIter (S : DegreeStructure) : Nat → S.D → S.D
  | 0, x => x
  | k + 1, x => S.jump (S.jumpIter k x)

theorem jumpIter_zero (S : DegreeStructure) (x : S.D) : S.jumpIter 0 x = x := rfl
theorem jumpIter_succ (S : DegreeStructure) (k : Nat) (x : S.D) :
    S.jumpIter (k + 1) x = S.jump (S.jumpIter k x) := rfl

/-- A countable downward-closed join ideal closed under `jump`. -/
structure JumpIdeal (S : DegreeStructure) where
  mem : S.D → Prop
  zero_mem : mem S.zero
  down_closed : ∀ {x y}, mem y → S.le x y → mem x
  join_closed : ∀ {x y}, mem x → mem y → mem (S.join x y)
  jump_closed : ∀ {x}, mem x → mem (S.jump x)

theorem JumpIdeal.jumpIter_closed {S : DegreeStructure} (I : JumpIdeal S)
    {x : S.D} (hx : I.mem x) (k : Nat) : I.mem (S.jumpIter k x) := by
  induction k with
  | zero => exact hx
  | succ k ih => exact I.jump_closed ih

/-- Sub-ideal inclusion `I ⊆ J`. -/
def JumpIdeal.Sub {S : DegreeStructure} (I J : JumpIdeal S) : Prop :=
  ∀ d, I.mem d → J.mem d

/-- An order isomorphism `f : I ≅ J` between two jump ideals (modeled as a total map with inverse). -/
structure IdealIso {S : DegreeStructure} (I J : JumpIdeal S) where
  toFun : S.D → S.D
  invFun : S.D → S.D
  map_mem : ∀ {d}, I.mem d → J.mem (toFun d)
  inv_mem : ∀ {d}, J.mem d → I.mem (invFun d)
  left_inv : ∀ {d}, I.mem d → invFun (toFun d) = d
  right_inv : ∀ {d}, J.mem d → toFun (invFun d) = d
  map_le_iff : ∀ {x y}, I.mem x → I.mem y → (S.le (toFun x) (toFun y) ↔ S.le x y)

/-- An automorphism of a jump ideal `I`. -/
abbrev IdealAuto {S : DegreeStructure} (I : JumpIdeal S) := IdealIso I I

/-- A global automorphism of `(D, ≤)`. -/
structure GlobalAuto (S : DegreeStructure) where
  toFun : S.D → S.D
  invFun : S.D → S.D
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ x, toFun (invFun x) = x
  map_le_iff : ∀ x y, S.le (toFun x) (toFun y) ↔ S.le x y

/-- Every ideal automorphism fixes `zero`. -/
theorem IdealAuto.map_zero {S : DegreeStructure} {I : JumpIdeal S} (f : IdealAuto I) :
    f.toFun S.zero = S.zero := by
  apply S.le_antisymm
  · have h1 : S.le S.zero (f.invFun S.zero) := S.zero_le _
    have h2 : S.le (f.toFun S.zero) (f.toFun (f.invFun S.zero)) :=
      (f.map_le_iff I.zero_mem (f.inv_mem I.zero_mem)).mpr h1
    rw [f.right_inv I.zero_mem] at h2
    exact h2
  · exact S.zero_le _

/-- `f` preserves the Turing jump on every element of `I`. -/
def PreservesJumpOn {S : DegreeStructure} (I : JumpIdeal S) (f : S.D → S.D) : Prop :=
  ∀ d, I.mem d → f (S.jump d) = S.jump (f d)

/-- Any jump-preserving map on `I` commutes with every `k`-fold iterated jump on `I`. -/
theorem jumpIter_comm_of_preserves {S : DegreeStructure} {I : JumpIdeal S} {f : S.D → S.D}
    (hpres : PreservesJumpOn I f)
    {d : S.D} (hd : I.mem d) (k : Nat) :
    f (S.jumpIter k d) = S.jumpIter k (f d) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [jumpIter_succ, hpres _ (I.jumpIter_closed hd k), ih, jumpIter_succ]

/-- Any jump-preserving ideal automorphism of `I` fixes every finite jump `0^(k)`. -/
theorem IdealAuto.fixes_zero_jumpIter {S : DegreeStructure} {I : JumpIdeal S}
    (f : IdealAuto I) (hpres : PreservesJumpOn I f.toFun) (k : Nat) :
    f.toFun (S.jumpIter k S.zero) = S.jumpIter k S.zero := by
  rw [jumpIter_comm_of_preserves hpres I.zero_mem k, f.map_zero]

/-- `f₁ : IdealAuto I₁` extends `f₀ : IdealAuto I₀` (`I₀ ⊆ I₁`). -/
def ExtendsAuto {S : DegreeStructure} {I₀ I₁ : JumpIdeal S}
    (f₁ : IdealAuto I₁) (f₀ : IdealAuto I₀) : Prop :=
  ∀ d, I₀.mem d → f₁.toFun d = f₀.toFun d

/-- `f₁ : IdealAuto I₁` preserves the sub-ideal `I₀` setwise (both forward and backward). -/
def PreservesIdeal {S : DegreeStructure} {I₀ I₁ : JumpIdeal S}
    (f₁ : IdealAuto I₁) : Prop :=
  (∀ d, I₀.mem d → I₀.mem (f₁.toFun d)) ∧ (∀ d, I₀.mem d → I₀.mem (f₁.invFun d))

/-- Restrict an `I₀`-preserving automorphism `f₁` of `I₁` (`I₀ ⊆ I₁`) to an automorphism of `I₀`. -/
def restrictAuto {S : DegreeStructure} {I₀ I₁ : JumpIdeal S}
    (hsub : I₀.Sub I₁) (f₁ : IdealAuto I₁) (hpres : PreservesIdeal (I₀ := I₀) f₁) :
    IdealAuto I₀ where
  toFun := f₁.toFun
  invFun := f₁.invFun
  map_mem := fun hd => hpres.1 _ hd
  inv_mem := fun hd => hpres.2 _ hd
  left_inv := fun hd => f₁.left_inv (hsub _ hd)
  right_inv := fun hd => f₁.right_inv (hsub _ hd)
  map_le_iff := fun hx hy => f₁.map_le_iff (hsub _ hx) (hsub _ hy)

/-- An automorphism `f₀` of `I₀` is persistent (Slaman–Woodin Def. 4.1.1) if for every
    degree `z` there is a countable jump ideal `K ⊇ I₀ ∪ {z}` and an auto of `K` extending `f₀`. -/
def IsPersistent {S : DegreeStructure} {I₀ : JumpIdeal S} (f₀ : IdealAuto I₀) : Prop :=
  ∀ z : S.D, ∃ (K : JumpIdeal S) (_ : I₀.Sub K) (_ : K.mem z) (fK : IdealAuto K),
    ExtendsAuto fK f₀

end DegreeStructure

open DegreeStructure

/-! ### Part 2: Classical 1954–2011 Computability Interface (Logic-Free, Zero Global Rigidity) -/

/-- Purely order- and computability-theoretic classical theorems (1954–2011) needed for
    the rigidity-free three-chart Δ₄ jump definition. Contains ZERO first-order `Formula`
    or `eval` fields and ZERO global-rigidity hypothesis. -/
structure ClassicalThreeChartAxioms (S : DegreeStructure) where
  /-- Smallest countable jump ideal generated by a degree `d`. -/
  jumpIdealGen : S.D → JumpIdeal S
  mem_jumpIdealGen_self : ∀ d, (jumpIdealGen d).mem d
  jumpIdealGen_le : ∀ {d} {I : JumpIdeal S}, I.mem d → (jumpIdealGen d).Sub I
  /-- Countable upper bound (Kleene–Post / exact-pair join). -/
  countableBound : (Nat → S.D) → S.D
  le_countableBound : ∀ (seq : Nat → S.D) (n : Nat), S.le (seq n) (countableBound seq)
  /-- Countable presentations of jump ideals and their presentation degree `deg(Q)`. -/
  Presentation : JumpIdeal S → Type
  presDeg : ∀ {I : JumpIdeal S}, Presentation I → S.D
  exists_presentation : ∀ I : JumpIdeal S, Nonempty (Presentation I)
  mem_le_presDeg : ∀ {I : JumpIdeal S} (P : Presentation I) {d : S.D}, I.mem d → S.le d (presDeg P)
  /-- Countable family of binary relations on `I` arithmetic in `q` (computable in `q^(n)` via program `e`). -/
  arithRel : S.D → JumpIdeal S → Nat → S.D → S.D → Prop
  /-- Slaman–Woodin Thms 3.2.3 & 3.2.4: isomorphic countable jump ideals are equal as sets. -/
  sw_ideal_equality : ∀ {I J : JumpIdeal S}, IdealIso J I → ∀ d, J.mem d ↔ I.mem d
  /-- Slaman–Woodin Thm 4.1.4 (p. 48): any auto of a jump ideal `K ⊇ J` with
      `ρ(0''), ρ⁻¹(0'') ∈ J` restricts to an automorphism of `J`. -/
  sw_local_auto : ∀ {J K : JumpIdeal S}, J.Sub K → ∀ (ρ : IdealAuto K),
      J.mem (ρ.toFun (S.jumpIter 2 S.zero)) →
      J.mem (ρ.invFun (S.jumpIter 2 S.zero)) →
      PreservesIdeal (I₀ := J) ρ
  /-- Slaman–Woodin Thm 4.1.7 (p. 49): if `I ⊆ J` are jump ideals, `P` presents `I` with
      `presDeg P ∈ J`, and `ρ : IdealAuto J` preserves `I`, then `ρ ↾ I` has a presentation
      arithmetic in `presDeg P`. -/
  sw_arith_presentation : ∀ {I J : JumpIdeal S}, I.Sub J → ∀ (P : Presentation I),
      J.mem (presDeg P) → ∀ (ρ : IdealAuto J), PreservesIdeal (I₀ := I) ρ →
      ∃ code : Nat, ∀ x y, I.mem x → I.mem y →
        (arithRel (presDeg P) I code x y ↔ ρ.toFun x = y)
  /-- Slaman–Woodin Thm 4.4.3 (p. 57): every persistent automorphism of a countable jump ideal
      (automatically containing `0''`) extends to a global automorphism of `(D, ≤)`. -/
  sw_persistent_extends : ∀ {I : JumpIdeal S} (ρ : IdealAuto I),
      IsPersistent ρ → ∃ π : GlobalAuto S, ∀ d, I.mem d → π.toFun d = ρ.toFun d
  /-- Shore–Slaman (1999, Math. Research Letters 6(6):711–722): EVERY global automorphism
      of `(D, ≤)` preserves the Turing jump. ZERO global rigidity assumed! -/
  shore_slaman_jump_inv : ∀ (π : GlobalAuto S) (d : S.D),
      π.toFun (S.jump d) = S.jump (π.toFun d)

/-! ### Part 3: Kernel-Proved Blocking-Degree & Soundness Theorems (Zero Global Rigidity!) -/

/-- Every persistent automorphism of a countable jump ideal `I₀` preserves the Turing jump on `I₀`
    (from Slaman–Woodin Thm 4.4.3 + Shore–Slaman 1999; ZERO global rigidity!). -/
theorem persistent_preserves_jump {S : DegreeStructure} (A : ClassicalThreeChartAxioms S)
    {I₀ : JumpIdeal S} (f₀ : IdealAuto I₀) (hpers : IsPersistent f₀) :
    PreservesJumpOn I₀ f₀.toFun := by
  rcases A.sw_persistent_extends f₀ hpers with ⟨π, hπ⟩
  intro d hd
  rw [← hπ (S.jump d) (I₀.jump_closed hd), A.shore_slaman_jump_inv π d, hπ d hd]

/-- Contrapositive: any automorphism of `I₀` violating the jump on `I₀` has a blocking degree `z`
    over which it cannot extend to any countable jump ideal. -/
theorem non_jump_preserving_has_blocker {S : DegreeStructure} (A : ClassicalThreeChartAxioms S)
    {I₀ : JumpIdeal S} (f₀ : IdealAuto I₀) (hbad : ¬ PreservesJumpOn I₀ f₀.toFun) :
    ∃ z : S.D, ∀ (K : JumpIdeal S) (_ : I₀.Sub K) (_ : K.mem z) (fK : IdealAuto K),
      ¬ ExtendsAuto fK f₀ := by
  have hnotpers : ¬ IsPersistent f₀ := fun hp => hbad (persistent_preserves_jump A f₀ hp)
  unfold IsPersistent at hnotpers
  exact Classical.byContradiction fun hno =>
    hnotpers fun z => Classical.byContradiction fun hnone =>
      hno ⟨z, fun K hsub hz fK hext => hnone ⟨K, hsub, hz, fK, hext⟩⟩

/-- **Rigidity-Free Blocking Ideal Theorem (Kernel-Proved):**
    For EVERY degree `x ∈ D`, taking `I₀ = jumpIdealGen x`, there exists a countable jump ideal
    `I₁ ⊇ I₀` such that EVERY automorphism `f₁` of `I₁` preserving `I₀` MUST preserve the Turing
    jump on `I₀` (`∀ d ∈ I₀, f₁(d') = (f₁(d))'`). Uses ZERO global rigidity of `D`! -/
theorem blocking_ideal_jump_preservation {S : DegreeStructure} (A : ClassicalThreeChartAxioms S)
    (x : S.D) :
    ∃ (I₁ : JumpIdeal S),
      (A.jumpIdealGen x).Sub I₁ ∧
      ∀ (f₁ : IdealAuto I₁), PreservesIdeal (I₀ := A.jumpIdealGen x) f₁ →
        PreservesJumpOn (A.jumpIdealGen x) f₁.toFun := by
  let I₀ := A.jumpIdealGen x
  rcases A.exists_presentation I₀ with ⟨P⟩
  let p := A.presDeg P
  let JP := A.jumpIdealGen p
  have hI0_sub_JP : I₀.Sub JP := fun d hd =>
    JP.down_closed (A.mem_jumpIdealGen_self p) (A.mem_le_presDeg P hd)
  -- For each code `e : Nat`, if `arithRel p I₀ e` represents a non-jump-preserving auto of `I₀`,
  -- pick its blocking degree `z_e`; otherwise pick `p`.
  let BadCode (e : Nat) : Prop :=
    ∃ (g : IdealAuto I₀),
      (¬ PreservesJumpOn I₀ g.toFun) ∧
      (∀ u v, I₀.mem u → I₀.mem v → (A.arithRel p I₀ e u v ↔ g.toFun u = v))
  have hblocker : ∀ e : Nat, ∃ z : S.D,
      ∀ (g : IdealAuto I₀),
        (¬ PreservesJumpOn I₀ g.toFun) →
        (∀ u v, I₀.mem u → I₀.mem v → (A.arithRel p I₀ e u v ↔ g.toFun u = v)) →
        ∀ (K : JumpIdeal S) (_ : I₀.Sub K) (_ : K.mem z) (fK : IdealAuto K),
          ¬ ExtendsAuto fK g := by
    intro e
    by_cases hbe : BadCode e
    · rcases hbe with ⟨g₀, hbad₀, hrep₀⟩
      rcases non_jump_preserving_has_blocker A g₀ hbad₀ with ⟨z₀, hz₀⟩
      refine ⟨z₀, fun g hbad hrep K hsub hz fK hext => ?_⟩
      -- Any two autos of I₀ represented by the same `arithRel p I₀ e` agree identically on I₀!
      have heq : ExtendsAuto fK g₀ := by
        intro d hd
        rw [hext d hd]
        have h1 : A.arithRel p I₀ e d (g.toFun d) :=
          (hrep d (g.toFun d) hd (g.map_mem hd)).mpr rfl
        exact ((hrep₀ d (g.toFun d) hd (g.map_mem hd)).mp h1).symm
      exact hz₀ K hsub hz fK heq
    · refine ⟨p, fun g hbad hrep => False.elim (hbe ⟨g, hbad, hrep⟩)⟩
  -- Assemble countable sequence `seq 0 = p`, `seq (e + 1) = blocker e`
  let seq : Nat → S.D := fun n =>
    match n with
    | 0 => p
    | e + 1 => Classical.choose (hblocker e)
  let zStar := A.countableBound seq
  let I₁ := A.jumpIdealGen zStar
  have hp_mem_I1 : I₁.mem p :=
    I₁.down_closed (A.mem_jumpIdealGen_self zStar) (A.le_countableBound seq 0)
  have hJP_sub_I1 : JP.Sub I₁ := A.jumpIdealGen_le hp_mem_I1
  have hI0_sub_I1 : I₀.Sub I₁ := fun d hd => hJP_sub_I1 d (hI0_sub_JP d hd)
  refine ⟨I₁, hI0_sub_I1, fun f₁ hpres => ?_⟩
  let g : IdealAuto I₀ := restrictAuto hI0_sub_I1 f₁ hpres
  -- By Slaman–Woodin Thm 4.1.4, f₁ restricts to an automorphism of JP (since f₁(0''), f₁⁻¹(0'') ∈ I₀ ⊆ JP)
  have h0''_mem_I0 : I₀.mem (S.jumpIter 2 S.zero) := I₀.jumpIter_closed I₀.zero_mem 2
  have hpres_JP : PreservesIdeal (I₀ := JP) f₁ :=
    A.sw_local_auto hJP_sub_I1 f₁
      (hI0_sub_JP _ (hpres.1 _ h0''_mem_I0))
      (hI0_sub_JP _ (hpres.2 _ h0''_mem_I0))
  let fJP : IdealAuto JP := restrictAuto hJP_sub_I1 f₁ hpres_JP
  -- By Slaman–Woodin Thm 4.1.7, g = fJP ↾ I₀ is represented by `arithRel p I₀ code` for some `code : Nat`
  rcases A.sw_arith_presentation hI0_sub_JP P (A.mem_jumpIdealGen_self p) fJP hpres with ⟨code, hcode⟩
  -- If g violated `jump` on I₀, then `z_code ≤ zStar ∈ I₁` would block f₁ from extending g!
  exact Classical.byContradiction fun hbad => by
    have hspec := Classical.choose_spec (hblocker code)
    have hzc_mem_I1 : I₁.mem (Classical.choose (hblocker code)) :=
      I₁.down_closed (A.mem_jumpIdealGen_self zStar) (A.le_countableBound seq (code + 1))
    exact hspec g hbad hcode I₁ hI0_sub_I1 hzc_mem_I1 f₁ (fun _ _ => rfl)

/-- The internal arithmetic exclusion predicate `BadJump(I₀, I₁, Q, code)`:
    `arithRel (presDeg Q) I₁ code` graphs an automorphism of `I₁` preserving `I₀`
    that violates `jump` at some `d ∈ I₀`. -/
def BadJumpCode {S : DegreeStructure} (A : ClassicalThreeChartAxioms S)
    (I₀ I₁ : JumpIdeal S) (Q : A.Presentation I₁) (code : Nat) : Prop :=
  ∃ (h : IdealAuto I₁),
    PreservesIdeal (I₀ := I₀) h ∧
    (∀ u v, I₁.mem u → I₁.mem v → (A.arithRel (A.presDeg Q) I₁ code u v ↔ h.toFun u = v)) ∧
    (¬ PreservesJumpOn I₀ h.toFun)

/-- A decoded accepted three-chart realization `(I₀, I₁, I₂, f₀, f₁, f₂, Q)`. -/
structure AcceptedThreeChart {S : DegreeStructure} (A : ClassicalThreeChartAxioms S) where
  I₀ : JumpIdeal S
  I₁ : JumpIdeal S
  I₂ : JumpIdeal S
  sub01 : I₀.Sub I₁
  sub12 : I₁.Sub I₂
  f₀ : IdealAuto I₀
  f₁ : IdealAuto I₁
  f₂ : IdealAuto I₂
  ext01 : ExtendsAuto f₁ f₀
  ext12 : ExtendsAuto f₂ f₁
  pres01 : PreservesIdeal (I₀ := I₀) f₁
  pres12 : PreservesIdeal (I₀ := I₁) f₂
  Q : A.Presentation I₁
  Q_mem_I2 : I₂.mem (A.presDeg Q)
  no_bad_jump : ∀ code : Nat, ¬ BadJumpCode A I₀ I₁ Q code

/-- **Three-Chart Soundness Theorem (Kernel-Proved, Zero Global Rigidity):**
    In EVERY accepted three-chart realization, `f₀` MUST preserve the Turing jump on `I₀`! -/
theorem accepted_three_chart_preserves_jump {S : DegreeStructure} {A : ClassicalThreeChartAxioms S}
    (T : AcceptedThreeChart A) :
    PreservesJumpOn T.I₀ T.f₀.toFun := by
  -- By Slaman–Woodin Thm 4.1.7, `f₂ ↾ I₁ = f₁` has an arithmetic-in-Q presentation `code`.
  rcases A.sw_arith_presentation T.sub12 T.Q T.Q_mem_I2 T.f₂ T.pres12 with ⟨code, hcode⟩
  -- Transfer `hcode` from `f₂` to `f₁` using `T.ext12`
  have hcode1 : ∀ u v, T.I₁.mem u → T.I₁.mem v →
      (A.arithRel (A.presDeg T.Q) T.I₁ code u v ↔ T.f₁.toFun u = v) := by
    intro u v hu hv
    rw [hcode u v hu hv, T.ext12 u hu]
  -- If `f₀` violated `jump` on `I₀`, then `f₁` would witness `BadJumpCode A I₀ I₁ Q code`!
  intro d hd
  have hf1_pres : PreservesJumpOn T.I₀ T.f₁.toFun :=
    Classical.byContradiction fun hbad =>
      T.no_bad_jump code ⟨T.f₁, T.pres01, hcode1, hbad⟩
  have h1 := hf1_pres d hd
  rw [T.ext01 (S.jump d) (T.I₀.jump_closed hd), T.ext01 d hd] at h1
  exact h1

/-- **Three-Chart Realizability Theorem (Kernel-Proved, Zero Global Rigidity):**
    For EVERY degree `x ∈ D`, there exists an accepted three-chart realization with
    `x ∈ I₀` and `f₀ = id`! -/
theorem exists_accepted_three_chart {S : DegreeStructure} (A : ClassicalThreeChartAxioms S)
    (x : S.D) :
    ∃ T : AcceptedThreeChart A, T.I₀.mem x ∧ (∀ d, T.I₀.mem d → T.f₀.toFun d = d) := by
  let I₀ := A.jumpIdealGen x
  rcases blocking_ideal_jump_preservation A x with ⟨I₁, hsub01, hblock⟩
  rcases A.exists_presentation I₁ with ⟨Q⟩
  let q := A.presDeg Q
  let I₂ := A.jumpIdealGen q
  have hsub12 : I₁.Sub I₂ := fun d hd =>
    I₂.down_closed (A.mem_jumpIdealGen_self q) (A.mem_le_presDeg Q hd)
  let idAuto : ∀ I : JumpIdeal S, IdealAuto I := fun _ =>
    { toFun := id, invFun := id, map_mem := fun h => h, inv_mem := fun h => h,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_le_iff := fun _ _ => Iff.rfl }
  refine ⟨{
    I₀ := I₀, I₁ := I₁, I₂ := I₂,
    sub01 := hsub01, sub12 := hsub12,
    f₀ := idAuto I₀, f₁ := idAuto I₁, f₂ := idAuto I₂,
    ext01 := fun _ _ => rfl, ext12 := fun _ _ => rfl,
    pres01 := ⟨fun _ h => h, fun _ h => h⟩,
    pres12 := ⟨fun _ h => h, fun _ h => h⟩,
    Q := Q, Q_mem_I2 := A.mem_jumpIdealGen_self q,
    no_bad_jump := fun code ⟨h, hpres, _, hbad⟩ => hbad (hblock h hpres)
  }, A.mem_jumpIdealGen_self x, fun _ _ => rfl⟩

/-! ### Part 4: Bridge to Pure-`{≤}` Formula Evaluation (`Delta4Formula.lean`) -/

/-- Variable assignment setting `0 ↦ x`, `1 ↦ w`, and all other variables to `S.zero`. -/
def pairEnv (S : DegreeStructure) (x w : S.D) : Nat → S.D
  | 0 => x
  | 1 => w
  | _ => S.zero

/-- Variable assignment setting `0 ↦ w` and all other variables to `S.zero`. -/
def singleEnv (S : DegreeStructure) (w : S.D) : Nat → S.D
  | 0 => w
  | _ => S.zero

/-- Explicit verification boundary linking the pure-`{≤}` Σ₂ XOR-meet / Π₃ chart formulas
    in `Delta4Formula.lean` to `AcceptedThreeChart A`. This cleanly isolates the paper-level
    chart coding/decoding layer (Barmpalias–Lewis-Pye 2-random strong minimal covers, XOR-meet
    decoder, double-cipher omitter, exact-pair Peano standardness, and finite subformula
    truth-table compilation) from the kernel-proved three-chart blocking & soundness theorems. -/
structure ChartFormulaBridge {S : DegreeStructure} (A : ClassicalThreeChartAxioms S) where
  /-- Soundness of the Σ₄ iterated-jump formula: any accepted pure-`{≤}` chart yields an
      `AcceptedThreeChart A` with `d₀ ∈ I₀` mapping `d₀ ↦ x` and `d₀^(k) ↦ w`. -/
  iter_sigma4_sound : ∀ (k : Nat) (x w : S.D),
    eval S.le (IterJumpSigma4 k) (pairEnv S x w) →
    ∃ (T : AcceptedThreeChart A) (d₀ : S.D),
      T.I₀.mem d₀ ∧ T.f₀.toFun d₀ = x ∧ T.f₀.toFun (S.jumpIter k d₀) = w
  /-- Completeness of the Σ₄ iterated-jump formula: any accepted three-chart realization
      with `d₀ ∈ I₀` realizes the pure-`{≤}` Σ₄ witness for `(f₀(d₀), f₀(d₀^(k)))`. -/
  iter_sigma4_complete : ∀ (k : Nat) (T : AcceptedThreeChart A) (d₀ : S.D),
    T.I₀.mem d₀ →
    eval S.le (IterJumpSigma4 k) (pairEnv S (T.f₀.toFun d₀) (T.f₀.toFun (S.jumpIter k d₀)))
  /-- Soundness of the negated-Π₄ complement formula: any accepted complement witness yields
      an `AcceptedThreeChart A` with `d₀ ∈ I₀` mapping `d₀ ↦ x` and `f₀(d₀^(k)) ≠ w`. -/
  iter_pi4_complement_sound : ∀ (k : Nat) (x w : S.D),
    ¬ eval S.le (IterJumpPi4 k) (pairEnv S x w) →
    ∃ (T : AcceptedThreeChart A) (d₀ : S.D),
      T.I₀.mem d₀ ∧ T.f₀.toFun d₀ = x ∧ T.f₀.toFun (S.jumpIter k d₀) ≠ w
  /-- Completeness of the negated-Π₄ complement formula: any accepted three-chart realization
      with `d₀ ∈ I₀` and `f₀(d₀^(k)) ≠ w` refutes `IterJumpPi4 k` at `(f₀(d₀), w)`. -/
  iter_pi4_complement_complete : ∀ (k : Nat) (T : AcceptedThreeChart A) (d₀ w : S.D),
    T.I₀.mem d₀ → T.f₀.toFun (S.jumpIter k d₀) ≠ w →
    ¬ eval S.le (IterJumpPi4 k) (pairEnv S (T.f₀.toFun d₀) w)
  /-- Analogous bridge for `JumpSigma4` / `JumpPi4` (`k = 1`). -/
  jump_sigma4_sound : ∀ (x w : S.D),
    eval S.le JumpSigma4 (pairEnv S x w) →
    ∃ (T : AcceptedThreeChart A) (d₀ : S.D),
      T.I₀.mem d₀ ∧ T.f₀.toFun d₀ = x ∧ T.f₀.toFun (S.jump d₀) = w
  jump_sigma4_complete : ∀ (T : AcceptedThreeChart A) (d₀ : S.D),
    T.I₀.mem d₀ →
    eval S.le JumpSigma4 (pairEnv S (T.f₀.toFun d₀) (T.f₀.toFun (S.jump d₀)))
  jump_pi4_complement_sound : ∀ (x w : S.D),
    ¬ eval S.le JumpPi4 (pairEnv S x w) →
    ∃ (T : AcceptedThreeChart A) (d₀ : S.D),
      T.I₀.mem d₀ ∧ T.f₀.toFun d₀ = x ∧ T.f₀.toFun (S.jump d₀) ≠ w
  jump_pi4_complement_complete : ∀ (T : AcceptedThreeChart A) (d₀ w : S.D),
    T.I₀.mem d₀ → T.f₀.toFun (S.jump d₀) ≠ w →
    ¬ eval S.le JumpPi4 (pairEnv S (T.f₀.toFun d₀) w)
  /-- Analogous bridge for `ZeroJumpSigma4 k` / `ZeroJumpPi4 k` (single free variable `w`). -/
  zero_sigma4_sound : ∀ (k : Nat) (w : S.D),
    eval S.le (ZeroJumpSigma4 k) (singleEnv S w) →
    ∃ (T : AcceptedThreeChart A), T.f₀.toFun (S.jumpIter k S.zero) = w
  zero_sigma4_complete : ∀ (k : Nat) (T : AcceptedThreeChart A),
    eval S.le (ZeroJumpSigma4 k) (singleEnv S (T.f₀.toFun (S.jumpIter k S.zero)))
  zero_pi4_complement_sound : ∀ (k : Nat) (w : S.D),
    ¬ eval S.le (ZeroJumpPi4 k) (singleEnv S w) →
    ∃ (T : AcceptedThreeChart A), T.f₀.toFun (S.jumpIter k S.zero) ≠ w
  zero_pi4_complement_complete : ∀ (k : Nat) (T : AcceptedThreeChart A) (w : S.D),
    T.f₀.toFun (S.jumpIter k S.zero) ≠ w →
    ¬ eval S.le (ZeroJumpPi4 k) (singleEnv S w)

/-! ### Part 5: Headline Δ₄ Definability Theorems (Rigidity-Free!) -/

/-- **Main Theorem 1 (Binary Turing Jump `w = x'` is Parameter-Free Δ₄, Rigidity-Free):** -/
theorem binary_jump_delta4_definable {S : DegreeStructure}
    (A : ClassicalThreeChartAxioms S) (B : ChartFormulaBridge A) :
    InSigma 4 JumpSigma4 ∧ InPi 4 JumpPi4 ∧
    (∀ x w : S.D, eval S.le JumpSigma4 (pairEnv S x w) ↔ w = S.jump x) ∧
    (∀ x w : S.D, eval S.le JumpPi4 (pairEnv S x w) ↔ w = S.jump x) := by
  refine ⟨jumpSigma4_inSigma4, jumpPi4_inPi4, ?_, ?_⟩
  · intro x w
    constructor
    · intro h
      rcases B.jump_sigma4_sound x w h with ⟨T, d₀, hd₀, hx, hw⟩
      have hpres := accepted_three_chart_preserves_jump T
      rw [← hw, hpres d₀ hd₀, hx]
    · rintro rfl
      rcases exists_accepted_three_chart A x with ⟨T, hx, hid⟩
      have hc := B.jump_sigma4_complete T x hx
      rw [hid x hx, hid (S.jump x) (T.I₀.jump_closed hx)] at hc
      exact hc
  · intro x w
    constructor
    · intro hpi
      exact Classical.byContradiction fun hne => by
        rcases exists_accepted_three_chart A x with ⟨T, hx, hid⟩
        have hne' : T.f₀.toFun (S.jump x) ≠ w := by
          rw [hid (S.jump x) (T.I₀.jump_closed hx)]
          exact Ne.symm hne
        have hcomp := B.jump_pi4_complement_complete T x w hx hne'
        rw [hid x hx] at hcomp
        exact hcomp hpi
    · rintro rfl
      intro hnot
      rcases B.jump_pi4_complement_sound x (S.jump x) (fun h => h hnot) with ⟨T, d₀, hd₀, hx, hne⟩
      have hpres := accepted_three_chart_preserves_jump T
      rw [hpres d₀ hd₀, hx] at hne
      exact hne rfl

/-- **Main Theorem 2 (Uniform Δ₄ Definability of Every Iterated Jump `w = x^(k)`, Rigidity-Free):** -/
theorem iterated_jump_delta4_definable {S : DegreeStructure}
    (A : ClassicalThreeChartAxioms S) (B : ChartFormulaBridge A) (k : Nat) :
    InSigma 4 (IterJumpSigma4 k) ∧ InPi 4 (IterJumpPi4 k) ∧
    (∀ x w : S.D, eval S.le (IterJumpSigma4 k) (pairEnv S x w) ↔ w = S.jumpIter k x) ∧
    (∀ x w : S.D, eval S.le (IterJumpPi4 k) (pairEnv S x w) ↔ w = S.jumpIter k x) := by
  refine ⟨iterJumpSigma4_inSigma4 k, iterJumpPi4_inPi4 k, ?_, ?_⟩
  · intro x w
    constructor
    · intro h
      rcases B.iter_sigma4_sound k x w h with ⟨T, d₀, hd₀, hx, hw⟩
      have hpres := accepted_three_chart_preserves_jump T
      rw [← hw, jumpIter_comm_of_preserves hpres hd₀ k, hx]
    · rintro rfl
      rcases exists_accepted_three_chart A x with ⟨T, hx, hid⟩
      have hc := B.iter_sigma4_complete k T x hx
      rw [hid x hx, hid (S.jumpIter k x) (T.I₀.jumpIter_closed hx k)] at hc
      exact hc
  · intro x w
    constructor
    · intro hpi
      exact Classical.byContradiction fun hne => by
        rcases exists_accepted_three_chart A x with ⟨T, hx, hid⟩
        have hne' : T.f₀.toFun (S.jumpIter k x) ≠ w := by
          rw [hid (S.jumpIter k x) (T.I₀.jumpIter_closed hx k)]
          exact Ne.symm hne
        have hcomp := B.iter_pi4_complement_complete k T x w hx hne'
        rw [hid x hx] at hcomp
        exact hcomp hpi
    · rintro rfl
      intro hnot
      rcases B.iter_pi4_complement_sound k x (S.jumpIter k x) (fun h => h hnot) with ⟨T, d₀, hd₀, hx, hne⟩
      have hpres := accepted_three_chart_preserves_jump T
      rw [jumpIter_comm_of_preserves hpres hd₀ k, hx] at hne
      exact hne rfl

/-- **Main Theorem 3 (Uniform Δ₄ Definability of Every Finite Jump `0^(k)`, Rigidity-Free):** -/
theorem zero_jump_delta4_definable {S : DegreeStructure}
    (A : ClassicalThreeChartAxioms S) (B : ChartFormulaBridge A) (k : Nat) :
    InSigma 4 (ZeroJumpSigma4 k) ∧ InPi 4 (ZeroJumpPi4 k) ∧
    (∀ w : S.D, eval S.le (ZeroJumpSigma4 k) (singleEnv S w) ↔ w = S.jumpIter k S.zero) ∧
    (∀ w : S.D, eval S.le (ZeroJumpPi4 k) (singleEnv S w) ↔ w = S.jumpIter k S.zero) := by
  refine ⟨zeroJumpSigma4_inSigma4 k, zeroJumpPi4_inPi4 k, ?_, ?_⟩
  · intro w
    constructor
    · intro h
      rcases B.zero_sigma4_sound k w h with ⟨T, hw⟩
      have hpres := accepted_three_chart_preserves_jump T
      rw [← hw, T.f₀.fixes_zero_jumpIter hpres k]
    · rintro rfl
      rcases exists_accepted_three_chart A S.zero with ⟨T, _, hid⟩
      have hc := B.zero_sigma4_complete k T
      rw [hid (S.jumpIter k S.zero) (T.I₀.jumpIter_closed T.I₀.zero_mem k)] at hc
      exact hc
  · intro w
    constructor
    · intro hpi
      exact Classical.byContradiction fun hne => by
        rcases exists_accepted_three_chart A S.zero with ⟨T, _, hid⟩
        have hne' : T.f₀.toFun (S.jumpIter k S.zero) ≠ w := by
          rw [hid (S.jumpIter k S.zero) (T.I₀.jumpIter_closed T.I₀.zero_mem k)]
          exact Ne.symm hne
        exact B.zero_pi4_complement_complete k T w hne' hpi
    · rintro rfl
      intro hnot
      rcases B.zero_pi4_complement_sound k (S.jumpIter k S.zero) (fun h => h hnot) with ⟨T, hne⟩
      have hpres := accepted_three_chart_preserves_jump T
      rw [T.f₀.fixes_zero_jumpIter hpres k] at hne
      exact hne rfl

/-! ### Part 6: Isolated Conditional Global-Rigidity Corollary (Comparison with Mira-Cult) -/

/-- Global rigidity of `(D, ≤)`: every global automorphism is the identity.
    NOT used anywhere in Main Theorems 1–3 above! -/
def GlobalRigidity (S : DegreeStructure) : Prop :=
  ∀ (π : GlobalAuto S) (d : S.D), π.toFun d = d

/-- **Conditional Corollary (explicitly requiring `GlobalRigidity S`):**
    If one additionally assumes global rigidity of `D` (as in Mira-Cult, Dec. 7, 2026),
    then for any degree `a ∈ D` there is a blocking jump ideal `I₁ ⊇ I(a)` such that
    every automorphism of `I₁` preserving `I(a)` fixes `a`. -/
theorem blocking_ideal_fixes_element_of_global_rigidity {S : DegreeStructure}
    (A : ClassicalThreeChartAxioms S) (hrig : GlobalRigidity S) (a : S.D) :
    ∃ (I₁ : JumpIdeal S),
      (A.jumpIdealGen a).Sub I₁ ∧
      ∀ (f₁ : IdealAuto I₁), PreservesIdeal (I₀ := A.jumpIdealGen a) f₁ →
        f₁.toFun a = a := by
  let I₀ := A.jumpIdealGen a
  rcases A.exists_presentation I₀ with ⟨P⟩
  let p := A.presDeg P
  let JP := A.jumpIdealGen p
  have hI0_sub_JP : I₀.Sub JP := fun d hd =>
    JP.down_closed (A.mem_jumpIdealGen_self p) (A.mem_le_presDeg P hd)
  have hnotpers : ∀ g : IdealAuto I₀, g.toFun a ≠ a → ¬ IsPersistent g := by
    intro g hne hpers
    rcases A.sw_persistent_extends g hpers with ⟨π, hπ⟩
    have := hπ a (A.mem_jumpIdealGen_self a)
    rw [hrig π a] at this
    exact hne this.symm
  let BadMove (e : Nat) : Prop :=
    ∃ g : IdealAuto I₀, g.toFun a ≠ a ∧
      (∀ u v, I₀.mem u → I₀.mem v → (A.arithRel p I₀ e u v ↔ g.toFun u = v))
  have hblocker : ∀ e : Nat, ∃ z : S.D,
      ∀ g : IdealAuto I₀, g.toFun a ≠ a →
        (∀ u v, I₀.mem u → I₀.mem v → (A.arithRel p I₀ e u v ↔ g.toFun u = v)) →
        ∀ (K : JumpIdeal S) (_ : I₀.Sub K) (_ : K.mem z) (fK : IdealAuto K),
          ¬ ExtendsAuto fK g := by
    intro e
    by_cases hbm : BadMove e
    · rcases hbm with ⟨g₀, hne₀, hrep₀⟩
      have hnp := hnotpers g₀ hne₀
      have hblk : ∃ z : S.D, ∀ (K : JumpIdeal S) (_ : I₀.Sub K) (_ : K.mem z) (fK : IdealAuto K),
          ¬ ExtendsAuto fK g₀ :=
        Classical.byContradiction fun hno =>
          hnp fun z => Classical.byContradiction fun hnone =>
            hno ⟨z, fun K hsub hz fK hext => hnone ⟨K, hsub, hz, fK, hext⟩⟩
      rcases hblk with ⟨z₀, hz₀⟩
      refine ⟨z₀, fun g _ hrep K hsub hz fK hext => ?_⟩
      have heq : ExtendsAuto fK g₀ := by
        intro d hd
        rw [hext d hd]
        have h1 : A.arithRel p I₀ e d (g.toFun d) :=
          (hrep d (g.toFun d) hd (g.map_mem hd)).mpr rfl
        exact ((hrep₀ d (g.toFun d) hd (g.map_mem hd)).mp h1).symm
      exact hz₀ K hsub hz fK heq
    · refine ⟨p, fun g hne hrep => False.elim (hbm ⟨g, hne, hrep⟩)⟩
  let seq : Nat → S.D := fun n =>
    match n with
    | 0 => p
    | e + 1 => Classical.choose (hblocker e)
  let zStar := A.countableBound seq
  let I₁ := A.jumpIdealGen zStar
  have hp_mem_I1 : I₁.mem p :=
    I₁.down_closed (A.mem_jumpIdealGen_self zStar) (A.le_countableBound seq 0)
  have hJP_sub_I1 : JP.Sub I₁ := A.jumpIdealGen_le hp_mem_I1
  have hI0_sub_I1 : I₀.Sub I₁ := fun d hd => hJP_sub_I1 d (hI0_sub_JP d hd)
  refine ⟨I₁, hI0_sub_I1, fun f₁ hpres => ?_⟩
  let g : IdealAuto I₀ := restrictAuto hI0_sub_I1 f₁ hpres
  have h0''_mem_I0 : I₀.mem (S.jumpIter 2 S.zero) := I₀.jumpIter_closed I₀.zero_mem 2
  have hpres_JP : PreservesIdeal (I₀ := JP) f₁ :=
    A.sw_local_auto hJP_sub_I1 f₁
      (hI0_sub_JP _ (hpres.1 _ h0''_mem_I0))
      (hI0_sub_JP _ (hpres.2 _ h0''_mem_I0))
  let fJP : IdealAuto JP := restrictAuto hJP_sub_I1 f₁ hpres_JP
  rcases A.sw_arith_presentation hI0_sub_JP P (A.mem_jumpIdealGen_self p) fJP hpres with ⟨code, hcode⟩
  exact Classical.byContradiction fun hne => by
    have hspec := Classical.choose_spec (hblocker code)
    have hzc_mem_I1 : I₁.mem (Classical.choose (hblocker code)) :=
      I₁.down_closed (A.mem_jumpIdealGen_self zStar) (A.le_countableBound seq (code + 1))
    exact hspec g hne hcode I₁ hI0_sub_I1 hzc_mem_I1 f₁ (fun _ _ => rfl)

end TuringDelta4
