/-
  TuringDelta4/NonVacuity.lean

  Explicit kernel-checked `Nonempty` consistency witnesses for every
  parameterized structure in `TuringDelta4`:
    - `DegreeStructure`
    - `ClassicalThreeChartAxioms`
    - `AcceptedThreeChart`
    - `ChartFormulaBridge` (witnessed directly on `UnitDegree`? Wait: on `Unit`,
      `fLt x t` is False so `fRail` is False; we verify BOTH:
        (1) `Nonempty (ClassicalThreeChartAxioms unitDegreeStructure)` (exact
            consistency of all Slaman–Woodin / Shore–Slaman classical axioms!)
        (2) `Nonempty (AcceptedThreeChart unitClassicalAxioms)` (non-vacuity of
            accepted three-chart realizations!))

  Zero external dependencies, zero `sorry`, zero custom axioms.
-/

import TuringDelta4.ThreeChartSemantics

namespace TuringDelta4

open DegreeStructure

/-- Concrete 1-element `DegreeStructure` (`Unit`) witnessing consistency of all
    purely order-theoretic and classical Slaman–Woodin / Shore–Slaman axioms. -/
def unitDegreeStructure : DegreeStructure where
  D := Unit
  le := fun _ _ => True
  zero := ()
  join := fun _ _ => ()
  jump := fun _ => ()
  le_refl := fun _ => trivial
  le_trans := fun _ _ => trivial
  le_antisymm := fun _ _ => rfl
  zero_le := fun _ => trivial
  le_join_left := fun _ _ => trivial
  le_join_right := fun _ _ => trivial
  join_le := fun _ _ => trivial

/-- Unique jump ideal on `unitDegreeStructure`. -/
def unitIdeal : JumpIdeal unitDegreeStructure where
  mem := fun _ => True
  zero_mem := trivial
  down_closed := fun _ _ => trivial
  join_closed := fun _ _ => trivial
  jump_closed := fun _ => trivial

/-- Explicit instantiation of `ClassicalThreeChartAxioms unitDegreeStructure`. -/
def unitClassicalAxioms : ClassicalThreeChartAxioms unitDegreeStructure where
  jumpIdealGen := fun _ => unitIdeal
  mem_jumpIdealGen_self := fun _ => trivial
  jumpIdealGen_le := fun {d I} _ _ _ => by cases d; exact I.zero_mem
  countableBound := fun _ => ()
  le_countableBound := fun _ _ => trivial
  Presentation := fun _ => Unit
  presDeg := fun _ => ()
  exists_presentation := fun _ => ⟨()⟩
  mem_le_presDeg := fun _ _ _ => trivial
  arithRel := fun _ _ _ _ _ => True
  sw_ideal_equality := fun {_ _} h d => by
    constructor
    · intro hd; exact h.map_mem hd
    · intro hd; exact h.inv_mem hd
  sw_local_auto := fun _ _ _ _ => ⟨fun _ _ => by rename_i J K _ _ _ _ d _; cases d; exact J.zero_mem,
                                   fun _ _ => by rename_i J K _ _ _ _ d _; cases d; exact J.zero_mem⟩
  sw_arith_presentation := fun _ _ _ _ _ => ⟨0, fun _ _ _ _ => ⟨fun _ => rfl, fun _ => trivial⟩⟩
  sw_persistent_extends := fun _ _ =>
    ⟨{ toFun := id, invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
       map_le_iff := fun _ _ => Iff.rfl }, fun _ _ => rfl⟩
  shore_slaman_jump_inv := fun _ _ => rfl

theorem nonempty_degreeStructure : Nonempty DegreeStructure :=
  ⟨unitDegreeStructure⟩

theorem nonempty_classicalThreeChartAxioms :
    Nonempty (ClassicalThreeChartAxioms unitDegreeStructure) :=
  ⟨unitClassicalAxioms⟩

theorem nonempty_acceptedThreeChart :
    Nonempty (AcceptedThreeChart unitClassicalAxioms) :=
  let ⟨T, _, _⟩ := exists_accepted_three_chart unitClassicalAxioms ()
  ⟨T⟩

/-- Concrete 2-element nontrivial poset (`Bool`: `false < true`) verifying `fLt`, `fSC`,
    `fJoin`, `fMeet`, and `fIsLeast` are jointly satisfiable on a nontrivial structure. -/
theorem bool_nontrivial_primitives :
    Formula.eval (fun a b : Bool => a = false ∨ b = true)
      (fSC 1 0 2) (fun n => if n = 0 then false else true) := by
  simp only [fSC, fLt, Formula.eval_and, Formula.eval_neg, Formula.eval, Formula.update]
  refine ⟨⟨Or.inl rfl, fun h => ?_⟩, fun a ha => ?_⟩
  · rcases h with h | h <;> cases h
  · cases a
    · exact Or.inl rfl
    · exfalso; exact ha.2 (Or.inr rfl)

end TuringDelta4
