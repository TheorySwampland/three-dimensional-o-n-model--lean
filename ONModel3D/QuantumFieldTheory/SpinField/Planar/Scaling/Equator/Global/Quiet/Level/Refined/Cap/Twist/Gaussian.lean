module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Gaussian testing of a continuous primary orbit. The real
translation and scale are absorbed into the integration variable.
Only the imaginary displacement enters the strip estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist

open MeasureTheory Filter
open scoped Topology

variable {a : ℝ → ℂ} {B : ℝ}

def wave (n : ℕ) (y u : ℝ) := Complex.exp (-((u:ℂ) - (n:ℂ)*y*Complex.I)^2)

def test (a : ℝ → ℂ) (n : ℕ) (z : ℂ) :=
  ∫ u : ℝ, wave n z.im u * a (z.re + u/n)

theorem size (n : ℕ) (y u : ℝ) :
    ‖wave n y u‖ = Real.exp (-1 * u^2) * Real.exp (((n:ℝ)*y)^2) := by
  rw [wave,Complex.norm_exp,← Real.exp_add]
  congr 1
  simp [pow_two]
  ring

theorem strip (hB : ∀ t, ‖a t‖ ≤ B) (n : ℕ) (h : ℝ) :
    ∃ C : ℝ, ∀ z : ℂ, |z.im| ≤ h → ‖test a n z‖ ≤ C := by
  let C := Real.exp (((n:ℝ)*h)^2) * B
  refine ⟨∫ u : ℝ, Real.exp (-1 * u^2) * C,fun z hz => ?_⟩
  apply norm_integral_le_of_norm_le ((integrable_exp_neg_mul_sq one_pos).mul_const C)
  filter_upwards with u
  rw [norm_mul,size,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  refine mul_le_mul (Real.exp_le_exp.mpr ?_) (hB _) (norm_nonneg _) (Real.exp_pos _).le
  apply sq_le_sq.mpr
  rw [abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (hz.trans (le_abs_self h)) (abs_nonneg _)

def Moderate (a : ℝ → ℂ) : Prop :=
  Continuous a ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ t, ‖a t‖ ≤ Real.exp (B * (1 + |t|))

theorem approximate (h : Moderate a) (t : ℝ) :
    Tendsto (fun n => test a n t) atTop (𝓝 (Real.sqrt Real.pi • a t)) := by
  obtain ⟨ha,B,hp,hB⟩ := h
  let w (u : ℝ) := Real.exp (-1*u^2)
  have he (n : ℕ) : test a n t = ∫ u : ℝ, w u • a (t + u/n) := by
    simp [test,wave,w,Complex.real_smul,Complex.ofReal_exp]
  have hl : Real.sqrt Real.pi • a t = ∫ u : ℝ, w u • a t := by
    rw [integral_smul_const]
    unfold w
    rw [integral_gaussian,div_one]
  simp only [he,hl]
  let C := Real.exp (B*(1 + |t|) + B^2/2)
  refine tendsto_integral_of_dominated_convergence (fun u => Real.exp (-(1/2)*u^2) * C) ?_
    ((integrable_exp_neg_mul_sq (half_pos one_pos)).mul_const C) ?_ ?_
  · intro n
    exact (show Continuous (fun u : ℝ => w u • a (t + u/n)) by unfold w; fun_prop).aestronglyMeasurable
  · intro n
    filter_upwards with u
    have h₁ : |u/(n:ℝ)| ≤ |u| := by
      cases n with
      | zero => simp
      | succ n =>
        rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (n+1) : (0:ℝ) ≤ ((n+1:ℕ):ℝ))]
        exact div_le_self (abs_nonneg _) (by simp)
    have h₂ := mul_le_mul_of_nonneg_left
      (show 1 + |t + u/n| ≤ 1 + |t| + |u| by linarith only [abs_add_le t (u/n),h₁]) hp
    have hw : 0 < w u := Real.exp_pos _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hw]
    refine (mul_le_mul_of_nonneg_left (hB _) hw.le).trans ?_
    unfold w C
    rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    nlinarith only [h₂,sq_abs u,sq_nonneg (B - |u|)]
  filter_upwards with u
  have hc := (tendsto_const_nhds (x := t)).add
    ((tendsto_const_nhds (x := u)).div_atTop tendsto_natCast_atTop_atTop)
  rw [add_zero] at hc
  exact (ha.continuousAt.tendsto.comp hc).const_smul _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist
end
