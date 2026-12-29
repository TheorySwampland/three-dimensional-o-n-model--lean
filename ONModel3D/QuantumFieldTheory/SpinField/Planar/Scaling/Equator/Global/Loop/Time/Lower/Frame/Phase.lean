module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Choice
public import Mathlib.MeasureTheory.Group.Circle
import Mathlib.Topology.Metrizable.Urysohn

/-! Measurable families of separating four-hole phases. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Frame

open Set

set_option synthInstance.maxSize 1024

/-- One positive atom number per hole. -/
abbrev Quad := Fin 4 → ℕ

/-- The support of the discrete four-hole coordinates. -/
abbrev Table := Quad → Bool

/-- One circle value per atom in each slot. -/
abbrev Phase := Fin 4 → ℕ → Circle

def value (z : Phase) (i : Quad) : Circle :=
  z 0 (i 0) * z 1 (i 1) * z 2 (i 2) * z 3 (i 3)

def Respects (t : Table) (z : Phase) : Prop :=
  ∀ i, t i = true → value z i = 1

def Moves (i : Quad) (z : Phase) : Prop := 1 ≤ ‖((value z i : Circle) : ℂ) - 1‖

theorem continuous_value (i : Quad) : Continuous fun z => value z i := by
  unfold value
  fun_prop

theorem measurable_value : Measurable (fun p : Phase × Quad => value p.1 p.2) := by
  exact measurable_from_prod_countable_left (fun i => (continuous_value i).measurable)

private theorem closed_phase (i : Quad) :
    IsClosed {p : Table × Phase | Respects p.1 p.2 ∧ Moves i p.2} := by
  have hc : IsClosed {p : Table × Phase | Respects p.1 p.2} := by
    rw [show {p : Table × Phase | Respects p.1 p.2} =
        ⋂ j : Quad, ({p : Table × Phase | p.1 j = false} ∪ {p | value p.2 j = 1}) by
      ext p
      simp only [mem_ofPred_eq,Respects,mem_iInter,mem_union]
      exact forall_congr' fun j => by cases p.1 j <;> simp]
    exact isClosed_iInter fun j => (isClosed_eq (by fun_prop) continuous_const).union
      (isClosed_eq ((continuous_value j).comp continuous_snd) continuous_const)
  exact hc.inter (isClosed_le continuous_const
    (((continuous_subtypeVal.comp ((continuous_value i).comp continuous_snd)).sub
      continuous_const).norm))

/-- The table itself is the parameter. No enumeration of group structures
or individual character extensions has to be measurable. -/
theorem phase_choice (i : Quad) :
    ∃ f : Table → Phase, Measurable f ∧ (∀ t, Respects t (f t)) ∧
      ∀ t, (∃ z, Respects t z ∧ Moves i z) → Moves i (f t) := by
  classical
  let S := {p : Table × Phase | Respects p.1 p.2 ∧ Moves i p.2}
  have hs : IsClosed S := closed_phase i
  let A := Prod.fst '' S
  have ha : MeasurableSet A := (isClosedMap_fst_of_compactSpace S hs).measurableSet
  have mem (t : Table) : t ∈ A ↔ ∃ z, (t,z) ∈ S := by
    constructor
    · rintro ⟨⟨t,z⟩,h,rfl⟩
      exact ⟨z,h⟩
    · rintro ⟨z,hz⟩
      exact ⟨(t,z),hz,rfl⟩
  obtain ⟨f,hf,h⟩ := compact_choice S hs
  refine ⟨A.piecewise f (fun _ _ _ => 1),hf.piecewise ha measurable_const,fun t => ?_,
    fun t ht => ?_⟩
  · by_cases ht : t ∈ A
    · rw [piecewise_eq_of_mem _ _ _ ht]
      exact (h t ((mem t).mp ht)).1
    · rw [piecewise_eq_of_notMem _ _ _ ht]
      intro j _
      simp [value]
  · rw [piecewise_eq_of_mem _ _ _ ((mem t).mpr ht)]
    exact (h t ht).2

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
