module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Report
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Choose the length of a comparison from its input scale. Positive
powers absorb all fixed constants, and growth along the window costs
a fixed number of powers independent of the spatial distance weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep

open Filter Real
open Selection.Meet (PositiveScale depth lower_depth)
open scoped Topology

variable {σ : Type*} {F : Filter σ} {y : σ → ℝ}

theorem absorb (hy : PositiveScale F y) {u v : ℝ} (hu : u < v) (C : ℝ) :
    ∀ᶠ s in F, C*(y s)^v ≤ (y s)^u := by
  have ht := (hy.zero.rpow_const (p := v-u) (.inr (sub_pos.mpr hu).le)).const_mul C
  rw [Real.zero_rpow (sub_pos.mpr hu).ne',mul_zero] at ht
  filter_upwards [hy.pos,ht.eventually_le_const one_pos] with s hs hc
  rw [Real.rpow_sub hs,← mul_div_assoc,div_le_one (Real.rpow_pos_of_pos hs _)] at hc
  exact hc

theorem growing (hy : PositiveScale F y) {D : ℕ} (hD : 0 < D) :
    Tendsto (depth y D) F atTop := by
  have ht := hy.window_top.const_mul_atTop ((Nat.cast_pos (α := ℝ)).mpr hD)
  exact tendsto_nat_ceil_atTop.comp ht

theorem depth_room (hy : PositiveScale F y) {D : ℕ} {H : ℝ} (hD : H ≤ D) :
    ∀ᶠ s in F, H*(1-log (y s)) ≤ depth y D s := by
  filter_upwards [hy.large] with s hs
  exact (mul_le_mul_of_nonneg_right hD (zero_le_one.trans hs)).trans (lower_depth _ _ _)

theorem power_price (D : ℕ) (R : ℝ) (hR : 1 ≤ R) :
    ∃ b : ℕ, ∀ {σ : Type*} {F : Filter σ} {y : σ → ℝ}, PositiveScale F y →
    ∀ C ≥ (0:ℝ), ∀ᶠ s in F, C*R^(3*depth y D s+2) ≤ y s^(-(b:ℝ)) := by
  obtain ⟨b,hb⟩ := exists_nat_gt ((3*((D:ℝ)+1)+2)*log R)
  refine ⟨b+1,?_⟩
  intro σ F y hy C hC
  have hg : ∀ᶠ s in F, ((3*depth y D s+2 : ℕ) : ℝ)*log R ≤ (b:ℝ)*Meet.window y s := by
    filter_upwards [hy.large,hy.upper_depth D] with s hs hd
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hb.le (zero_le_one.trans hs))
    rw [mul_right_comm (3*((D:ℝ)+1)+2) (log R)]
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith only [hs,hd]) (Real.log_nonneg hR)
  have ht := (hy.zero.const_mul (C*exp b))
  rw [mul_zero] at ht
  filter_upwards [hy.pos,ht.eventually_le_const one_pos,hy.growth b hg] with s hs ht he
  rw [Real.exp_natCast_mul, Real.exp_log (zero_lt_one.trans_le hR)] at he
  rw [Real.rpow_neg hs.le,Real.rpow_natCast,← one_div,le_div_iff₀ (by positivity),pow_succ]
  calc
    _ = C*(R^(3*depth y D s+2)*y s^b)*y s := by ring
    _ ≤ C*exp b*y s := by gcongr
    _ ≤ _ := ht

theorem shield (hy : PositiveScale F y) {D : ℕ} {γ : ℝ} (hγ : 0 ≤ γ)
    (hD : 8 ≤ γ*D) (C : ℝ) :
    ∀ᶠ s in F, C*(y s)⁻¹ ≤ y s^((3:ℝ)/2)*exp (γ*((depth y D s:ℝ)/2)) := by
  filter_upwards [hy.pos,hy.zero.eventually_le_const zero_lt_one,absorb hy (u := -(5:ℝ)/2) (v := -1) (by norm_num) C] with s hs h1 he
  rw [Real.rpow_neg hs.le,Real.rpow_one] at he
  refine he.trans ?_
  rw [show -(5:ℝ)/2 = 3/2+(-4) by norm_num,Real.rpow_add hs]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hs.le _)
  rw [Real.rpow_def_of_pos hs,Real.exp_le_exp]
  have hz := mul_le_mul_of_nonneg_left (lower_depth y D s) hγ
  unfold Meet.window at hz
  have hl := Real.log_nonpos hs.le h1
  nlinarith only [mul_le_mul_of_nonneg_right hD (sub_nonneg.mpr (hl.trans zero_le_one)),hz]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep
