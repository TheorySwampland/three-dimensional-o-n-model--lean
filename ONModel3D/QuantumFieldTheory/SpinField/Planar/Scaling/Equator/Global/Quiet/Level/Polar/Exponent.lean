module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Polar.Sweep
import Mathlib.Analysis.Real.Sqrt

/-! Exponentials of angular integrals and of their reflected sums.
The common quadratic tail bound turns convergence of exponents in
square space into convergence of the exponentials in the same space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Polar

open Critical Filter MeasureTheory Real
open Selection.Letter.Packet.Field.Plane (zeroMirror)
open scoped Topology

variable {Q : FieldLaw 2} {σ : ℝ} {x y : Lp ℝ 2 Q.toMeasure}

def exponential (hσ : 0 < σ) (hx : Tame Q.toMeasure rate σ x) : Lp ℝ 2 Q.toMeasure :=
  (hx.exp_mem rate_pos hσ).toLp _

theorem exponential_ae (hσ : 0 < σ) (hx : Tame Q.toMeasure rate σ x) :
    ⇑(exponential hσ hx) =ᵐ[Q.toMeasure] fun w => exp (x w) :=
  (hx.exp_mem rate_pos hσ).coeFn_toLp

theorem exponential_estimate (hσ : 0 < σ) (hx : Tame Q.toMeasure rate σ x)
    (hy : Tame Q.toMeasure rate σ y) :
    ‖exponential hσ hx - exponential hσ hy‖^2 ≤
      4 * ‖x-y‖ * exp (4 * (σ^2/(2*rate))) := by
  by_cases he : x = y
  · subst y
    simp
  have hd := (Lp.memLp x).sub (Lp.memLp y)
  have h₁ := Tame.compare rate_pos hσ hx hy hd (norm_pos_iff.mpr (sub_ne_zero.mpr he))
    (norm_sq_sub_eq x y).symm.le
  rw [norm_sq_sub_eq]
  refine (integral_congr_ae ?_).le.trans h₁
  filter_upwards [exponential_ae hσ hx,exponential_ae hσ hy] with w hw hw'
  rw [hw,hw']

theorem exponential_tendsto {X : ℕ → Lp ℝ 2 Q.toMeasure} (hσ : 0 < σ)
    (hX : ∀ n, Tame Q.toMeasure rate σ (X n)) (hy : Tame Q.toMeasure rate σ y)
    (ht : Tendsto X atTop (𝓝 y)) :
    Tendsto (fun n => exponential hσ (hX n)) atTop (𝓝 (exponential hσ hy)) := by
  have h := ((tendsto_iff_norm_sub_tendsto_zero.mp ht).const_mul 4).mul_const
    (exp (4 * (σ^2/(2*rate))))
  rw [mul_zero,zero_mul] at h
  have h' := squeeze_zero (fun n => sq_nonneg ‖exponential hσ (hX n) - exponential hσ hy‖)
    (fun n => exponential_estimate hσ (hX n) hy) h
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have hu := (continuous_sqrt.tendsto 0).comp h'
  simpa only [Function.comp_def,sqrt_zero,sqrt_sq (norm_nonneg _)] using hu

variable (hm : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure)

def doubled (x : Lp ℝ 2 Q.toMeasure) : Lp ℝ 2 Q.toMeasure :=
  x + Lp.compMeasurePreserving _ hm x

theorem doubled_ae (x : Lp ℝ 2 Q.toMeasure) :
    ⇑(doubled hm x) =ᵐ[Q.toMeasure] fun w => x w + x (zeroMirror w) := by
  filter_upwards [Lp.coeFn_add x (Lp.compMeasurePreserving _ hm x),
    Lp.coeFn_compMeasurePreserving x hm] with w he hw
  rw [doubled,he,Pi.add_apply,hw]
  rfl

theorem doubled_continuous : Continuous (doubled hm) :=
  continuous_id.add (Lp.isometry_compMeasurePreserving hm).continuous

theorem doubled_smul (T : ℝ) (x : Lp ℝ 2 Q.toMeasure) :
    doubled hm (T • x) = T • doubled hm x := by
  rw [doubled,doubled,smul_add]
  exact congrArg (T • x + ·) (map_smul (Lp.compMeasurePreservingₗᵢ ℝ _ hm) T x)

theorem doubled_tame (hx : Tame Q.toMeasure rate σ x) :
    Tame Q.toMeasure rate (2*σ) (doubled hm x) :=
  (Tame.add rate_pos hx (hx.comp hm)).congr (doubled_ae hm x).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Polar
