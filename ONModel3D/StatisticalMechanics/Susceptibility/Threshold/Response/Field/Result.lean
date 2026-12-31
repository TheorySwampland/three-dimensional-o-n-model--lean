module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Response.Field.Sample
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Response.Field.Power

/-! Thermal invisibility of any fixed local neutral cosine to any
power of a compact magnetic test. The common temperature is selected
with the countable family of uniform boxes alone. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Response.Field

open Filter PhaseDiagram Synchronous QuantumFieldTheory.SpinField Critical Planar.Scaling
open scoped Topology

variable {β b ρ : ℝ} [NonGaussian.IsBoundaryPhase β] {p : XY.Charge Site}
  {S : LatticeFamily} {z : ℕ → ℝ} {g : SpinTest 2} {C : ℝ}

/-- The units may be chosen on the individual meshes. Only an eventual
upper bound in the susceptibility unit is needed. -/
theorem decay (h : Regular Window.family b β) (hb : 0 ≤ b)
    (hp : ∀ z : Circle, p (fun _ => z) = 1) (hS : IsRawField S) (hg : HasCompactSupport ⇑g)
    (hz : ∀ᶠ n : ℕ in atTop, z n ^ 2 * (boxSum (XY.freeState β) (2^n) / ((2:ℝ)^n)^3) ≤ C)
    (m : ℕ) (hρ : ρ < 3) :
    Tendsto (fun n : ℕ => ((2:ℝ)^n)^ρ * ProbabilityTheory.covariance
      (fun σ => ((z n • S (reciprocal (2^n) (by positivity)) σ) g)^m)
      (cosine p) (XY.freeState β).toMeasure) atTop (𝓝 0) := by
  obtain ⟨d, hd⟩ := support hg
  obtain ⟨D, hD, hw⟩ := weight_bound g d
  refine (power h hb hp hz hw hD m hρ).congr fun n => ?_
  rw [mark_apply, cov_eq_covariance, read_power hS (by positivity) (hd (2^n) (by positivity))]
  simp only [Nat.cast_pow, Nat.cast_ofNat]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Response.Field
