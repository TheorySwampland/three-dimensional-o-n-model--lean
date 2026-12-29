module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral.Phase

/-! # Spectral trajectories and their translation energy -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral

open MeasureTheory Set

variable {q r : ℝ}

open Poisson Plane
open scoped InnerProductSpace

variable {g : ℝ → ℝ} {σ : Measure ℝ} {C : ℝ}

@[expose] noncomputable def trajectory (q : ℝ) (g : ℝ → ℝ) (m a s : ℝ) :=
  phase q m (profile q (jet q g 0 0) a s)

@[expose] noncomputable def energy (q : ℝ) (h : σ ≤ ENNReal.ofReal C • weight q) (g : ℝ → ℝ) :=
  (⟪transfer q h (profile q (jet q g 0 0) 0 0),
    transfer q h (Complex.I • momentum q (profile q (jet q g 0 0) 0 0))⟫_ℂ).im

theorem trajectory_zero (q : ℝ) (g : ℝ → ℝ) (a s : ℝ) :
    trajectory q g 0 a s = profile q (jet q g 0 0) a s := by
  refine Lp.ext ?_
  filter_upwards [phase_apply q 0 (profile q (jet q g 0 0) a s)] with x hx
  rw [trajectory,hx]
  simp

theorem trajectory_norm (q : ℝ) (h : σ ≤ ENNReal.ofReal C • weight q)
    (g : ℝ → ℝ) (m a s : ℝ) :
    ‖transfer q h (trajectory q g m a s)‖ ^ 2 = cost q h g a s := by
  rw [cost]
  refine congrArg (· ^ 2) (Lp.norm_eq_norm_of_ae_eq ?_)
  have hn := (Measure.absolutelyContinuous_of_le_smul h).ae_eq
    (phase_apply q m (profile q (jet q g 0 0) a s))
  filter_upwards [transfer_apply q h (trajectory q g m a s),
    transfer_apply q h (profile q (jet q g 0 0) a s),hn] with x hx hy hz
  rw [hx,hy,trajectory,hz]
  simp [Complex.norm_exp]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral
