module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Rectangle
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Gaussian testing commutes with each finite displacement up
a bounded analytic strip. No bound uniform in the approximating
sequence is needed in the interior. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist

open Complex Set

variable {F : ℂ → ℂ} {h : ℝ} {n : ℕ} {a g : ℝ → ℂ}

structure Trace (F : ℂ → ℂ) (h : ℝ) (g a : ℝ → ℂ) : Prop where
  pos : 0 < h
  cont : ContinuousOn F {z | z.im ∈ Icc 0 h}
  hol : DifferentiableOn ℂ F {z | z.im ∈ Ioo 0 h}
  bound : ∃ C : ℝ, ∀ z, z.im ∈ Icc 0 h → ‖F z‖ ≤ C
  front : ∀ t : ℝ, F t = g t
  back : ∀ t : ℝ, F (t+h*I) = a t

theorem Trace.decay (f : Trace F h g a) (hn : 0 < n) (z : ℂ) :
    ∃ B, Decay (fun w => kernel z w * F (w/n)) (n*h) B := by
  obtain ⟨C,hC⟩ := f.bound
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hc (w : ℂ) (hw : w.im ∈ Icc 0 (n*h)) : (w/n).im ∈ Icc 0 h := by
    rw [div_natCast_im]
    exact ⟨div_nonneg hw.1 hp.le,(div_le_iff₀ hp).mpr (by linarith only [hw.2])⟩
  have hd (w : ℂ) (hw : w.im ∈ Ioo 0 (n*h)) : (w/n).im ∈ Ioo 0 h := by
    rw [div_natCast_im]
    exact ⟨div_pos hw.1 hp,(div_lt_iff₀ hp).mpr (by linarith only [hw.2])⟩
  have hk : Differentiable ℂ (kernel z) := by unfold kernel; fun_prop
  refine ⟨Real.exp (2*(n*h)^2 + 2*‖z‖^2)*C,mul_pos hp f.pos,
    hk.continuous.continuousOn.mul (f.cont.comp (continuous_id.div_const _).continuousOn hc),
    hk.differentiableOn.mul (f.hol.comp (differentiable_id.div_const _).differentiableOn hd),?_⟩
  intro w hw
  rw [norm_mul,← mul_assoc,← Real.exp_add]
  refine mul_le_mul ((kernel_bound z w).trans (Real.exp_le_exp.mpr ?_))
    (hC _ (hc _ hw)) (norm_nonneg _) (Real.exp_pos _).le
  nlinarith only [sq_le_sq₀ hw.1 (mul_pos hp f.pos).le |>.mpr hw.2]

theorem Trace.shift (f : Trace F h g a) (hn : 0 < n) (z : ℂ) :
    test a n z = test g n (z+h*I) := by
  obtain ⟨B,hB⟩ := f.decay hn (n*(z+h*I))
  have hu : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [test_eq _ hn,test_eq _ hn]
  refine Eq.trans ?_ (Eq.trans hB.integral.symm ?_)
  · refine MeasureTheory.integral_congr_ae (.of_forall fun x => ?_)
    dsimp only
    rw [← f.back]
    push_cast
    rw [show ((x:ℂ)+n*h*I)/n = x/n+h*I by field_simp]
    congr 1
    unfold kernel
    rw [show (x:ℂ)+n*h*I - n*(z+h*I) = x - n*z by ring]
  refine MeasureTheory.integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [← f.front]
  simp only [ofReal_zero,zero_mul,add_zero,ofReal_div,ofReal_natCast]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist
