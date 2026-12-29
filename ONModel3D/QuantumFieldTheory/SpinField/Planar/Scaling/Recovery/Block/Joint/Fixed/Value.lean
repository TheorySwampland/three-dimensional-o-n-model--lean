module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-! For arbitrary coupling spaces, read a conditional value directly on
the positive fiber of the finite record. Null fibers are irrelevant. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Joint.Fixed

open MeasureTheory Filter
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {I : Type} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    {u : Ξ → I} {Y : Ξ → ℝ}

omit [Fintype I] in
theorem value (hu : Measurable u) (hy : Integrable Y ρ)
    (x : Ξ) (hp : ρ.real {z | u z = u x} ≠ 0) :
    (∫ z in {z | u z = u x}, Y z ∂ρ) / ρ.real {z | u z = u x} =
      (ρ[Y | MeasurableSpace.comap u inferInstance]) x := by
  let A := MeasurableSpace.comap u inferInstance
  let P := ρ[Y | A]
  have hm : Measurable[A] P := stronglyMeasurable_condExp.measurable
  obtain ⟨T,_,ht⟩ := hm (measurableSet_singleton (P x))
  have hc : MeasurableSet[A] {z | u z = u x} :=
    ⟨{u x},measurableSet_singleton _,rfl⟩
  have he : Set.EqOn P (fun _ => P x) {z | u z = u x} := by
    intro z hz
    change z ∈ P ⁻¹' {P x}
    rw [← ht,Set.mem_preimage,show u z = u x from hz,← Set.mem_preimage,ht]
    rfl
  rw [← setIntegral_condExp hu.comap_le hy hc]
  change (∫ z in {z | u z = u x}, P z ∂ρ) / ρ.real {z | u z = u x} = P x
  rw [setIntegral_congr_fun (hu.comap_le _ hc) he,setIntegral_const,smul_eq_mul,
    mul_div_cancel_left₀ _ hp]

omit [MeasurableSpace I] [MeasurableSingletonClass I] in
theorem positive (ρ : Measure Ξ) [IsProbabilityMeasure ρ] (u : Ξ → I) :
    ∀ᵐ x ∂ρ, ρ.real {z | u z = u x} ≠ 0 := by
  have h : ∀ᵐ x ∂ρ, ∀ i, u x = i → ρ.real {z | u z = i} ≠ 0 := by
    refine ae_all_iff.mpr fun i => ?_
    by_cases hi : ρ {z | u z = i} = 0
    · have he : ∀ᵐ x ∂ρ, u x ≠ i := by rw [ae_iff]; simpa using hi
      exact he.mono fun _ h he => (h he).elim
    exact .of_forall fun _ _ => (ENNReal.toReal_pos hi (measure_ne_top _ _)).ne'
  exact h.mono fun x hx => hx _ rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Joint.Fixed
