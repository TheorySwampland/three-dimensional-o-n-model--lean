module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Decay

/-!
# Vanishing error in the true response

The estimate at every fixed positive distance is needed before any
limiting value has been identified for the measured factors.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Filter
open scoped Topology

theorem ReportScaleBound.tendsto_prediction {h : ℕ → ℝ} {a δ η ρ : ℝ} {Y : ℕ → Observable}
    (hh : ReportScaleBound h a δ) (hη : 0 < η)
    (he : ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℕ in atTop, (R : ℝ) ^ 3 * prediction (Y R) ⌊ρ * R⌋₊ ≤
      C * h R ^ η) :
    Tendsto (fun R : ℕ => (R : ℝ) ^ 3 * prediction (Y R) ⌊ρ * R⌋₊) atTop (𝓝 0) := by
  obtain ⟨C, _, hc⟩ := he
  have ht := (hh.tendsto_zero.rpow_const (Or.inr hη.le)).const_mul C
  rw [Real.zero_rpow hη.ne', mul_zero] at ht
  exact squeeze_zero' (.of_forall fun _ => mul_nonneg (by positivity) (prediction_nonneg _ _)) hc ht

namespace UniformElimination

variable {P : Observable → Prop} {L : Observable → ℝ} {U : Observable} {ε η : ℝ}

theorem tendsto_prediction {X : ℕ → Observable} {h : ℕ → ℝ} {r : ℕ → ℕ}
    {a δ A C p q : ℝ}
    (he : UniformElimination P L U ε η) (hpred : PredictionComparison P)
    (hε : 0 ≤ ε) (hη : 0 < η) (hh : ReportScaleBound h a δ)
    (hA : 0 < A) (hC : 0 < C) (hr : Tendsto r atTop atTop)
    (hsize : ∀ᶠ R : ℕ in atTop, (r R : ℝ) ≤ A * (R * h R) * (1 + Real.log (1 / h R)) ^ p)
    (hX : ∀ᶠ R in atTop, P (X R) ∧ DependsOn (X R) (box (r R) : Set Site))
    (hstart : ∀ᶠ R : ℕ in atTop, ((R : ℝ) * h R) ^ 3 * prediction (X R) (r R) ≤
      C * (1 + Real.log (1 / h R)) ^ q)
    (ρ : ℝ) (hρ : 0 < ρ) :
    Tendsto (fun R : ℕ => (R : ℝ) ^ 3 * prediction (X R - L (X R) • U) ⌊ρ * R⌋₊)
      atTop (𝓝 0) :=
  hh.tendsto_prediction (Y := fun R => X R - L (X R) • U) (half_pos hη)
    (he.local_prediction hpred hε hη hh hA hC hr hsize hX hstart ρ hρ)

end UniformElimination

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
