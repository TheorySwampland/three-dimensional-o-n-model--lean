module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Definition
public import Mathlib.MeasureTheory.OuterMeasure.AE

/-! Ambient null events are present at every positive width. An intersection
of decreasing records also commutes with completion along a countable scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Footprint

open Filter MeasureTheory Set QFTInfra.Foundation Critical
open scoped symmDiff

variable {μ : FieldLaw 2} {m : MeasurableSpace (Field 2)}

theorem completed_eq_sup_null (hm : m ≤ ambient) : completed μ m = m ⊔ completed μ ⊥ := by
  refine le_antisymm ?_ (sup_le (le_completed hm) (completed_mono bot_le))
  rintro A ⟨⟨B,hB,hAB⟩,hA⟩
  have hnull : MeasurableSet[completed μ ⊥] (A ∆ B) := by
    refine ⟨⟨∅,@MeasurableSet.empty (Field 2) ⊥,?_⟩,hA.symmDiff (hm B hB)⟩
    filter_upwards [hAB] with x hx
    change x ∈ A ↔ x ∈ B at hx
    change x ∈ A ∆ B ↔ x ∈ (∅ : Set (Field 2))
    simp [Set.mem_symmDiff,hx]
  have hB' := (show m ≤ m ⊔ completed μ ⊥ from le_sup_left) B hB
  have hN' := (show completed μ ⊥ ≤ m ⊔ completed μ ⊥ from le_sup_right) _ hnull
  have hc := hB'.symmDiff hN'
  rwa [symmDiff_comm A B,← symmDiff_assoc,symmDiff_self,bot_symmDiff] at hc

theorem completed_eq_of_null_le (hm : m ≤ ambient) (hn : completed μ ⊥ ≤ m) : completed μ m = m :=
  (completed_eq_sup_null hm).trans (sup_eq_left.mpr hn)

theorem completed_small (μ : FieldLaw 2) (V : Set ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    completed μ (small μ V ρ) = small μ V ρ := by
  apply completed_eq_of_null_le (small_le μ V ρ)
  have h : completed μ ⊥ ≤ patchGerm μ ∅ := completed_mono bot_le
  exact h.trans (patch_le_small isCompact_empty (empty_subset V) (by simpa using hρ))

theorem completed_J0 (μ : FieldLaw 2) (V : Set ℂ) : completed μ (J0 μ V) = J0 μ V := by
  refine completed_eq_of_null_le (J0_le μ V) (le_iInf fun ρ => le_iInf fun hρ => ?_)
  rw [← completed_small μ V hρ]
  exact completed_mono bot_le

theorem completed_J (μ : FieldLaw 2) (E : Set ℂ) : completed μ (J μ E) = J μ E := by
  refine completed_eq_of_null_le (J_le μ E) ?_
  have h : completed μ ⊥ ≤ J0 μ ∅ := by
    rw [← completed_J0 μ ∅]
    exact completed_mono bot_le
  exact h.trans (J0_le_J isOpen_empty (by simp) (by simp))

/-- Use the upper limit of measurable representatives before adjoining null events. -/
theorem completed_iInf_nat {f : ℕ → MeasurableSpace (Field 2)} (hf : Antitone f) :
    completed μ (⨅ n, f n) = ⨅ n, completed μ (f n) := by
  refine le_antisymm (le_iInf fun n => completed_mono (iInf_le _ n)) ?_
  intro A hA
  have h (n : ℕ) : MeasurableSet[completed μ (f n)] A := MeasurableSpace.measurableSet_iInf.mp hA n
  choose B hB hEq using fun n => (h n).1
  let C : Set (Field 2) := ⋂ n : ℕ, ⋃ k : ℕ, ⋃ _ : n ≤ k, B k
  have htail (j : ℕ) : C = ⋂ n : ℕ, ⋃ k : ℕ, ⋃ _ : n+j ≤ k, B k := by
    ext x
    simp only [C,mem_iInter,mem_iUnion]
    constructor
    · exact fun hx n => hx (n+j)
    · intro hx n
      obtain ⟨k,hk,hxk⟩ := hx n
      exact ⟨k,le_trans (Nat.le_add_right ..) hk,hxk⟩
  have hC : MeasurableSet[⨅ n, f n] C := by
    refine MeasurableSpace.measurableSet_iInf.mpr fun j => ?_
    rw [htail j]
    refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun hk => ?_
    exact hf (le_trans (Nat.le_add_left ..) hk) _ (hB k)
  refine ⟨⟨C,hC,?_⟩,(h 0).2⟩
  filter_upwards [eventually_countable_forall.mpr hEq] with x hx
  change x ∈ A ↔ x ∈ C
  simp only [C,mem_iInter,mem_iUnion]
  constructor
  · exact fun h n => ⟨n,le_rfl,by rwa [← hx n]⟩
  · intro h
    obtain ⟨k,_,hk⟩ := h 0
    rwa [hx k]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Footprint
end
