module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Packet.Transform
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Linarith

/-! Integration by parts gives rapid decay throughout the closed upper half-plane. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Packet

open Filter MeasureTheory Complex Set
open scoped ContDiff

variable {g : ℝ → ℝ} {z : ℂ}

private theorem next (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (z : ℂ) :
    ‖z‖ * ‖value g z‖ = ‖value (_root_.deriv g) z‖ := by
  let u := fun x => (g x : ℂ)
  let u' := fun x => Complex.ofReal (_root_.deriv g x)
  let v := fun x : ℝ => Complex.exp (I*z*(x:ℂ))
  have hv : Continuous v := by unfold v; fun_prop
  have hu : Continuous u := continuous_ofReal.comp hg.continuous
  have hd : Continuous u' := continuous_ofReal.comp (hg.continuous_deriv (by simp))
  have hs : HasCompactSupport u := hc.comp_left (g := Complex.ofReal) rfl
  have hs' : HasCompactSupport u' := hc.deriv.comp_left (g := Complex.ofReal) rfl
  have h (x : ℝ) : HasDerivAt v (I*z * v x) x := by
    simpa only [v,ofReal_one,mul_one,mul_comm] using (((hasDerivAt_id' x).ofReal_comp).const_mul (I*z)).cexp
  have hi := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := u) (v := v) (u' := u') (v' := fun x => I*z * v x)
    (fun x _ => (hg.differentiable (by simp) x).hasDerivAt.ofReal_comp)
    (fun x _ => h x)
    ((hu.mul (continuous_const.mul hv)).integrable_of_hasCompactSupport hs.mul_right)
    ((hd.mul hv).integrable_of_hasCompactSupport hs'.mul_right)
    ((hu.mul hv).integrable_of_hasCompactSupport hs.mul_right)
  have he : I*z * value g z = - value (_root_.deriv g) z := by
    refine Eq.trans ?_ hi
    rw [value,← integral_const_mul]
    exact integral_congr_ae (.of_forall fun _ => mul_left_comm _ _ _)
  simpa only [norm_mul,norm_I,one_mul,norm_neg] using congrArg norm he

private theorem mass (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hp : tsupport g ⊆ Ioi 0) (hz : 0 ≤ z.im) :
    ‖value g z‖ ≤ ∫ x, ‖g x‖ := by
  refine norm_integral_le_of_norm_le (hg.continuous.integrable_of_hasCompactSupport hc).norm
    (.of_forall fun x => ?_)
  by_cases hx : x ∈ tsupport g
  · rw [norm_mul,Complex.norm_real,norm_exp]
    refine mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr ?_)
    rw [mul_re,ofReal_im,mul_zero,sub_zero,ofReal_re,mul_re,I_re,I_im,zero_mul,one_mul,zero_sub]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) (show 0 < x from hp hx).le
  simp [image_eq_zero_of_notMem_tsupport hx]

private theorem weighted (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hp : tsupport g ⊆ Ioi 0) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 0 ≤ z.im → ‖z‖ ^ k * ‖value g z‖ ≤ C := by
  induction k generalizing g with
  | zero =>
    exact ⟨_,integral_nonneg (fun _ => norm_nonneg (g _)),
      fun z hz => by rw [pow_zero,one_mul]; exact mass hg hc hp hz⟩
  | succ k ih =>
    obtain ⟨C,hC,h⟩ := ih (contDiff_infty_iff_deriv.mp hg).2 hc.deriv (tsupport_deriv_subset.trans hp)
    refine ⟨C,hC,fun z hz => ?_⟩
    rw [pow_succ,mul_assoc,next hg hc]
    exact h z hz

theorem decay (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (hp : tsupport g ⊆ Ioi 0)
    (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 0 ≤ z.im → ‖value g z‖ ≤ C/(1+‖z‖)^k := by
  obtain ⟨C,hC,h⟩ := weighted hg hc hp k
  obtain ⟨B,hB,h'⟩ := weighted hg hc hp 0
  refine ⟨2^k * (B+C+1),by positivity,fun z hz => ?_⟩
  rw [le_div_iff₀' (by positivity)]
  by_cases hw : ‖z‖ ≤ 1
  · have hb := h' z hz
    rw [pow_zero,one_mul] at hb
    exact mul_le_mul (pow_le_pow_left₀ (by positivity)
      (show 1+‖z‖ ≤ 2 by linarith) k) (by linarith) (norm_nonneg _) (by positivity)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (show 1+‖z‖ ≤ 2 * ‖z‖ by linarith) k) (norm_nonneg _)).trans ?_
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((h _ hz).trans (by linarith)) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Packet
