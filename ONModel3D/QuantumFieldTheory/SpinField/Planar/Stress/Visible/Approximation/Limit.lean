module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Wall.Definition
public import Mathlib.Topology.Instances.Matrix

/-! # Passing an exterior-power estimate to bounded Borel observations -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Wall

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Filter NonGaussian WallGate
open scoped Topology

namespace Approximation

variable {k : ℕ}

theorem tendsto_det {A : ℕ → Matrix (Fin k) (Fin k) ℝ} {B : Matrix (Fin k) (Fin k) ℝ}
    (h : ∀ i j, Tendsto (fun n => A n i j) atTop (𝓝 (B i j))) :
    Tendsto (fun n => (A n).det) atTop (𝓝 B.det) := by
  have hc : Continuous (fun M : Matrix (Fin k) (Fin k) ℝ => M.det) := continuous_id.matrix_det
  have ht : Tendsto A atTop (𝓝 B) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => h i j
  exact (hc.tendsto _).comp ht

variable (μ : ProbabilityMeasure (SpinConfiguration 2))

theorem abs_limit {F : Observable} {f : ℕ → Observable} {R : ℝ}
    (hc : ∀ n, Continuous (f n)) (hb : ∀ n x, |f n x| ≤ R)
    (h : ∀ᵐ σ ∂μ.toMeasure, Tendsto (fun n => f n σ) atTop (𝓝 (F σ))) :
    Tendsto (fun n => ∫ σ, |f n σ| ∂μ.toMeasure) atTop (𝓝 (∫ σ, |F σ| ∂μ.toMeasure)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => R)
    (fun n => (hc n).abs.aestronglyMeasurable) (integrable_const _) ?_ ?_
  · exact fun n => Eventually.of_forall fun σ => by
      simpa only [Real.norm_eq_abs, abs_abs] using hb n σ
  · exact h.mono fun _ hσ => hσ.abs

theorem pair_limit {F G : Observable} {f g : ℕ → Observable} {R D : ℝ}
    (hc : ∀ n, Continuous (f n)) (hd : ∀ n, Continuous (g n))
    (hb : ∀ n x, |f n x| ≤ R) (ha : ∀ n x, |g n x| ≤ D)
    (hf : ∀ᵐ σ ∂μ.toMeasure, Tendsto (fun n => f n σ) atTop (𝓝 (F σ)))
    (hg : ∀ᵐ σ ∂μ.toMeasure, Tendsto (fun n => g n σ) atTop (𝓝 (G σ))) :
    Tendsto (fun n => ∫ σ, f n σ * g n σ ∂μ.toMeasure) atTop
      (𝓝 (∫ σ, F σ * G σ ∂μ.toMeasure)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => R * D)
    (fun n => ((hc n).fun_mul (hd n)).aestronglyMeasurable) (integrable_const _) ?_ ?_
  · exact fun n => Eventually.of_forall fun σ => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hb n σ) (ha n σ) (abs_nonneg _) ((abs_nonneg _).trans (hb n σ))
  · filter_upwards [hf, hg] with σ h₁ h₂
    exact h₁.mul h₂

end Approximation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Wall
end
