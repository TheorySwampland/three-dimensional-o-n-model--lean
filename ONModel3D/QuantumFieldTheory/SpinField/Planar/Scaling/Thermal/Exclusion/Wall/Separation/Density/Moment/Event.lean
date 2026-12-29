module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Moment.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Moment.Mass

/-! The two auxiliary nonnegative measures need no separate
normalization. Subtract the fixed one after passing to a continuity
event on both sides. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Bridge

open Filter MeasureTheory Set
open scoped Topology

variable {ι : Type*} {l : Filter ι} {k : ℕ}
    {P : ι → FiniteMeasure (Fin k → ℝ)} {μ : FiniteMeasure (Fin k → ℝ)}
    {E : Set (Fin k → ℝ)} {ε : ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {F : Ω → ℝ} {Y : Ω → (Fin k → ℝ)} {g : (Fin k → ℝ) → ℝ}

variable [IsFiniteMeasure ν] {U : Lp ℝ 2 ν}

theorem Matches.probability (h : Matches l P Y U) (hy : Regular ν Y)
    (hp : ∀ i u (n : ℕ), Integrable (fun x => form u x ^ n) (P i).toMeasure)
    (hm : MeasurableSet E) (he : ∀ᵐ σ ∂ν, ∀ᶠ y in 𝓝 (Y σ), y ∈ E ↔ Y σ ∈ E) :
    Tendsto (fun i => (P i).toMeasure.real E) l
      (𝓝 (((plus U).law Y).toMeasure.real E - ((minus U).law Y).toMeasure.real E)) := by
  have ht := (h.positive hy hp).event hm ((plus U).settled hy.meas he)
  refine (ht.sub_const (((minus U).law Y).toMeasure.real E)).congr fun i => ?_
  rw [FiniteMeasure.toMeasure_add,measureReal_add_apply,add_sub_cancel_right]

theorem Matches.bound (h : Matches l P Y U) (hy : Regular ν Y)
    (hp : ∀ i u (n : ℕ), Integrable (fun x => form u x ^ n) (P i).toMeasure)
    {C : ℝ} (hc : ‖U‖^2 ≤ C)
    (hm : MeasurableSet E) (he : ∀ᵐ σ ∂ν, ∀ᶠ y in 𝓝 (Y σ), y ∈ E ↔ Y σ ∈ E)
    (hε : 0 < ε) :
    ∀ᶠ i in l, ((P i).toMeasure.real E)^2 ≤ C * ν.real {σ | Y σ ∈ E} + ε := by
  have ht := (h.probability hy hp hm he).pow 2
  have h₁ := (split_bound U hy.meas hm).trans (mul_le_mul_of_nonneg_right hc measureReal_nonneg)
  exact (ht.eventually_lt_const (h₁.trans_lt (lt_add_of_pos_right _ hε))).mono fun _ h' => h'.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Bridge
end
