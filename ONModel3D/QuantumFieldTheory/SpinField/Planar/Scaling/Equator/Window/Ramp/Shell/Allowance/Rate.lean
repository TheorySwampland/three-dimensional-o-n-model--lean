module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Joint.Allowance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Tail.Criterion
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose one even clipping order for a whole batch of magnetic
windows. It grows slowly enough for the two interaction tests and
fast enough to pay every fixed power of the scale ratio. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Allowance

open Filter Budget.Trial.Magnetic.Signs.Tail

variable {s t N H : ℝ}

def cutoff (s N : ℝ) := 2 * ⌈N^(s/4)⌉₊

theorem even (s N : ℝ) : Even (cutoff s N) :=
  ⟨⌈N^(s/4)⌉₊,two_mul _⟩

theorem cutoff_bounds (hs : 0 < s) (hn : 1 ≤ N) :
    2 ≤ cutoff s N ∧ N^(s/4) ≤ (cutoff s N : ℝ) ∧ (cutoff s N : ℝ) ≤ 4*N^(s/4) := by
  have hh := Real.one_le_rpow hn (by positivity : 0 ≤ s/4)
  have hl := Nat.le_ceil (N^(s/4))
  have hu := Nat.ceil_lt_add_one (zero_le_one.trans hh)
  have ht : (2:ℝ) ≤ cutoff s N := by
    rw [cutoff,Nat.cast_mul,Nat.cast_two]
    linarith
  refine ⟨by exact_mod_cast ht,?_⟩
  rw [cutoff,Nat.cast_mul,Nat.cast_two]
  constructor <;> linarith

theorem rate_cutoff (hs : 0 < s) (hn : 1 ≤ N) :
    rate (cutoff s N) ≤ 4 * Real.exp (-(1/4) * N^(s/4)) := by
  have hu := (cutoff_bounds hs hn).2.1
  have hb : (3/4:ℝ) ≤ Real.exp (-(1/4)) := by
    linarith only [Real.add_one_le_exp (-(1/4))]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 4)
  refine (pow_le_pow_left₀ (by norm_num) hb (cutoff s N)).trans ?_
  rw [← Real.exp_natCast_mul,Real.exp_le_exp]
  linarith only [hu]

theorem rate_power (hs : 0 < s) (hH : 0 ≤ H) (a : ℝ) :
    ∀ᶠ N : ℝ in atTop, H*N^a * rate (cutoff s N) ≤ 1/2 := by
  have ht : 0 < s/4 := by positivity
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (a/(s/4)) (1/4)
    (by norm_num)).comp (tendsto_rpow_atTop ht)
  have he := h.const_mul (4*H)
  rw [mul_zero] at he
  filter_upwards [he.eventually_le_const (by norm_num : (0:ℝ) < 1/2),eventually_ge_atTop 1]
    with N hb hn
  have hN := zero_lt_one.trans_le hn
  dsimp only [Function.comp_def] at hb
  rw [← Real.rpow_mul hN.le,mul_div_cancel₀ _ ht.ne'] at hb
  exact (mul_le_mul_of_nonneg_left (rate_cutoff hs hn) (by positivity : 0 ≤ H*N^a)).trans
    (le_trans (le_of_eq (by ring)) hb)

theorem smaller {a b : ℝ} (hab : a < b) (K : ℝ) :
    ∀ᶠ N : ℝ in atTop, K*N^a ≤ N^b := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.mpr hab)).eventually_ge_atTop K,
    eventually_gt_atTop 0] with N h hn
  rw [Real.rpow_sub hn] at h
  exact (le_div_iff₀ (by positivity)).mp h

theorem cutoff_small (hs : 0 < s) (hH : 0 ≤ H) :
    ∀ᶠ N : ℝ in atTop, (cutoff s N:ℝ)^2 * (H*N^(-s)) ≤ (1/1024:ℝ)^2 := by
  filter_upwards [smaller (show s/4*2 + -s < (0:ℝ) by linarith) (16*H*1024^2),
    eventually_ge_atTop 1] with N he hn
  have hN := zero_lt_one.trans_le hn
  have hh := (cutoff_bounds hs hn).2.2
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hh 2)
    (by positivity : 0 ≤ H*N^(-s))).trans ?_
  rw [mul_pow,← Real.rpow_mul_natCast hN.le,Nat.cast_ofNat,mul_mul_mul_comm,
    ← Real.rpow_add hN]
  rw [Real.rpow_zero] at he
  linarith only [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Allowance
end
