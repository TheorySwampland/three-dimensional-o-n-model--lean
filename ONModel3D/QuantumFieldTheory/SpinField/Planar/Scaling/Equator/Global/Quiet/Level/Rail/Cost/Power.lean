module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Bridge.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Reserve half the pressure exponent for the transverse
estimates and the other half for the logarithm of the strong
truncation length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Rail.Cost

open Real Set Wing

def exponent : ℝ := 1-1/144000
def factor (m : ℝ) := (m*m^(-exponent))^36
def depth (m : ℝ) := m^(-1/4:ℝ)
def strong (m : ℝ) := m^(-1/4+1/2000:ℝ)
def loss (m : ℝ) := m^(1/2000:ℝ)
def exterior (A m w : ℝ) := A*factor m*min (Wing.weight w) (Wing.weight (depth m))
def interior (A m w : ℝ) := A*factor m*min (Wing.weight (Bridge.short (4*w))) (Wing.weight (depth m))

variable {m A w : ℝ}

theorem exponent_mem : exponent ∈ Ioo (3/4:ℝ) 1 := by norm_num [exponent]

theorem factor_eq (hm : 0 < m) : factor m = m^(1/4000:ℝ) := by
  have hi : m*m^(-exponent) = m^(1-exponent) := by
    rw [sub_eq_add_neg,rpow_add hm,rpow_one]
  rw [factor,hi,← rpow_mul_natCast hm.le]
  norm_num [exponent]

theorem factor_le (hm : 1 ≤ m) : factor m ≤ loss m := by
  rw [factor_eq (zero_lt_one.trans_le hm),loss]
  exact rpow_le_rpow_of_exponent_le hm (by norm_num)

theorem depth_mem (hm : 1 ≤ m) : depth m ∈ Ioc (0:ℝ) 1 := by
  have hp := zero_lt_one.trans_le hm
  refine ⟨rpow_pos_of_pos hp _,?_⟩
  simpa only [depth,rpow_zero] using rpow_le_rpow_of_exponent_le hm (by norm_num : (-1/4:ℝ) ≤ 0)

theorem factor_weight (hm : 1 ≤ m) : factor m*Wing.weight (depth m) ≤ 1000*strong m := by
  have hp := zero_lt_one.trans_le hm
  have hd := (depth_mem hm).1
  have hl := log_le_sub_one_of_pos (rpow_pos_of_pos hp (1/4000))
  rw [log_rpow hp] at hl
  have hh : 1-log (depth m) ≤ 1000*m^(1/4000:ℝ) := by
    rw [depth,log_rpow hp]
    linarith only [hl]
  have hf : 0 ≤ factor m := by unfold factor; positivity
  rw [weight_formula hd]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh hd.le) hf).trans_eq ?_
  rw [factor_eq hp,depth,strong]
  calc
    _ = 1000*(m^(-1/4:ℝ)*(m^(1/4000:ℝ)*m^(1/4000:ℝ))) := by ring
    _ = _ := by rw [← rpow_add hp,← rpow_add hp]; norm_num

theorem min_bound (hm : 1 ≤ m) (ha : 0 ≤ A) (w : ℝ) :
    A*factor m*min (Wing.weight w) (Wing.weight (depth m)) ≤ 1000*A*strong m := by
  have hf : 0 ≤ factor m := by unfold factor; positivity
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
    (min_le_right _ _) hf).trans (factor_weight hm)) ha).trans_eq ?_
  ring

theorem short_mem (hw : w ∈ Ioc (0:ℝ) (1/100)) :
    Bridge.short (4*w) ∈ Ioc (0:ℝ) 1 := by
  have hp := hw.1
  exact ⟨rpow_pos_of_pos (by positivity) _,
    rpow_le_one (by positivity) (by linarith only [hw.2]) (by norm_num)⟩

theorem short_weight (hw : w ∈ Ioc (0:ℝ) (1/100)) :
    Wing.weight (Bridge.short (4*w)) ≤ 32*w^(11/10:ℝ)*log (exp 1/w) := by
  have hp := hw.1
  have hu := short_mem hw
  have h₁ : Bridge.short (4*w) ≤ 16*w^(11/10:ℝ) := by
    rw [Bridge.short,mul_rpow (by norm_num) hp.le]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4)
      (by norm_num : (11/10:ℝ) ≤ 2)).trans (by norm_num)
  have h₂ : 1-log (Bridge.short (4*w)) ≤ 2*log (exp 1/w) := by
    rw [Bridge.short,log_rpow (by positivity),log_mul (by norm_num) hp.ne',
      log_div (exp_pos _).ne' hp.ne',log_exp]
    linarith only [log_nonpos hp.le (hw.2.trans (by norm_num)),log_nonneg (by norm_num : (1:ℝ) ≤ 4)]
  rw [weight_formula hu.1]
  exact (mul_le_mul h₁ h₂ (by linarith only [log_nonpos hu.1.le hu.2]) (by positivity)).trans_eq
    (by ring)

theorem min_pos (hm : 1 ≤ m) (ha : 0 ≤ A) (hw : w ∈ Ioc (0:ℝ) 1) :
    0 ≤ A*factor m*min (Wing.weight w) (Wing.weight (depth m)) :=
  mul_nonneg (mul_nonneg ha (by unfold factor; positivity))
    (le_min (weight_pos hw).le (weight_pos (depth_mem hm)).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Rail.Cost
end
