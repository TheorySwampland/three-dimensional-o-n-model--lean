module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Log.Translate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Whole
import Mathlib.Tactic.Linarith

/-! Rigidity directly from periodic Gaussian tests on one row.
The same physical angular estimate provides the growth condition
needed to differentiate and then remove the Gaussian convolution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Log

open Filter Real Set
open scoped Topology

variable {a : ℝ → ℂ} {d p : ℝ}

theorem moderate (h : Continuous a) (hd : 0 < d) (hp : p ∈ Icc (0:ℝ) 1)
    (hw : Windows a d p) : Moderate a := by
  obtain ⟨R,hR,hs⟩ := (changes hp hw).1
  obtain ⟨B,hB,hb⟩ := bound h hd hR hs
  refine ⟨h,B+1,by linarith only [hB],fun t => (hb t).trans ?_⟩
  have hv : B ≤ exp B := by linarith only [Real.add_one_le_exp B]
  refine (mul_le_mul_of_nonneg_right hv (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  linarith only [abs_nonneg t,mul_nonneg hB (abs_nonneg t)]

theorem classify_periodic (h : Continuous a ∧ ∀ n : ℕ, 0 < n →
    Function.Periodic (test a n) ((2:ℂ)*π*Complex.I)) (hd : 0 < d)
    (hp : p ∈ Icc (0:ℝ) 1) (hw : Windows a d p) :
    (∀ t, a t = a 0) ∧ (p < 1 → ∀ t, a t = 0) := by
  have hm := moderate h.1 hd hp hw
  obtain ⟨⟨R,hR,hs⟩,hx⟩ := changes hp hw
  obtain ⟨B,hB,hb⟩ := bound h.1 hd hR hs
  have he (t : ℝ) : a t = a 0 := by
    refine smul_right_injective ℂ (Real.sqrt_pos.mpr pi_pos).ne'
      (tendsto_nhds_unique (approximate hm t) ?_)
    apply (approximate hm 0).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨C,hC⟩ := strip hb hB hn (2*(2*π))
    exact rigid (hm.entire hn) (h.2 n hn) hC _ _
  exact ⟨he,fun hi => vanishes hd he (hx hi)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Log
end
