module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Form.Coefficient
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Weak.Coefficient

/-! A fresh rotation with the test velocity and its diagonal derivative gives
the negative divergence, before division by the density of the observations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Form

open MeasureTheory Moderate Elliptic
open Weak (axis amplitude)
open scoped ContDiff

variable {N : ℕ+} {T I : Type} [Fintype T] [DecidableEq T] [Fintype I] (S : Finset T)
  (ν : Measure (I → Spin N)) [IsFiniteMeasure ν] (ℓ : T → I) (b c : Fin N) (w : T → ℝ)
  {ψ : (S → ℝ) → ℝ}

def trial (ψ : (S → ℝ) → ℝ) (ξ : S → ℝ) (i : S) (σ : I → Spin N) : ℝ :=
  ((ξ i - axis ℓ c σ i) * D i ψ ξ - D i (D i ψ) ξ) * amplitude S ℓ b c w i ξ σ

omit [Fintype I] in
theorem continuous_trial (ψ : (S → ℝ) → ℝ) (ξ : S → ℝ) (i : S) :
    Continuous (trial S ℓ b c w ψ ξ i) :=
  (((continuous_const.sub (Weak.continuous_axis_apply ℓ c i)).mul continuous_const).sub
    continuous_const).mul ((Weak.probe_amplitude S ℓ b c w i).cont ξ)

theorem integral_trial (hψ : ContDiff ℝ ∞ ψ) (ξ : S → ℝ) (i : S) :
    ∫ σ, trial S ℓ b c w ψ ξ i σ ∂ν =
      -D i (fun x => Weak.A S ν ℓ b c w i x * D i ψ x) ξ := by
  let f := amplitude S ℓ b c w i ξ
  let U (σ : I → Spin N) := (ξ i - axis ℓ c σ i) * f σ
  have hf : Continuous f := (Weak.probe_amplitude S ℓ b c w i).cont ξ
  have hu : Continuous U := (continuous_const.sub (Weak.continuous_axis_apply ℓ c i)).mul hf
  have hi := Record.integrable_continuous (μ := ν) hf
  have hj := Record.integrable_continuous (μ := ν) hu
  have he : trial S ℓ b c w ψ ξ i = fun σ => D i ψ ξ * U σ - D i (D i ψ) ξ * f σ := by
    funext σ
    dsimp only [trial, U, f]
    ring
  rw [D_mul ((Weak.A_c1 S ν ℓ b c w i).differentiable one_ne_zero)
    ((c1 (smooth_D hψ i)).differentiable one_ne_zero), Weak.D_A, he,
    integral_sub (hj.const_mul _) (hi.const_mul _), integral_const_mul, integral_const_mul]
  change D i ψ ξ * (∫ σ, U σ ∂ν) - D i (D i ψ) ξ * (∫ σ, f σ ∂ν) =
    -(-(∫ σ, U σ ∂ν) * D i ψ ξ + (∫ σ, f σ ∂ν) * D i (D i ψ) ξ)
  ring

theorem integral_trials (hψ : ContDiff ℝ ∞ ψ) (ξ : S → ℝ) :
    ∫ σ, ∑ i, trial S ℓ b c w ψ ξ i σ ∂ν = -divergence (Weak.A S ν ℓ b c w) ψ ξ := by
  rw [integral_finsetSum _ (fun i _ =>
    Record.integrable_continuous (continuous_trial S ℓ b c w ψ ξ i)), divergence,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => integral_trial S ν ℓ b c w hψ ξ i

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Form
end
