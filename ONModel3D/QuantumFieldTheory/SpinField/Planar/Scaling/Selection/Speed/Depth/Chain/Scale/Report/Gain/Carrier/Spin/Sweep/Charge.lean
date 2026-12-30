module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep.Cut
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sum the retained clipping errors over all past times.
The first input contributes an extra term that decays from the left endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep

open Filter Real Finset
open Selection.Meet (PositiveScale depth)

variable {D r y c γ : ℝ}

def charge (D r y : ℝ) (i j : ℕ) := D*(entry y i*r^(j-i))

def margin (D r : ℝ) := D*(1-r)⁻¹

theorem margin_pos (hD : 0 < D) (hr : r < 1) : 0 < margin D r :=
  mul_pos hD (inv_pos.mpr (sub_pos.mpr hr))

theorem rate_pow (hr : 0 < r) (hc : c ≤ -log r) (i : ℕ) :
    r^i ≤ exp (-(c*i)) := by
  have he : r^i = exp ((i:ℝ)*log r) := by rw [Real.exp_natCast_mul,Real.exp_log hr]
  rw [he,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) i)]

theorem rate_step (hr : 0 < r) (hc : c ≤ -log r) {i j : ℕ} (hi : i ≤ j) :
    r^(j-i) ≤ exp (-(c*((j:ℝ)-i))) := by
  simpa only [Nat.cast_sub hi] using rate_pow hr hc (j-i)

theorem charge_sum (hD : 0 < D) (hr : r ∈ Set.Ioo (0:ℝ) 1) (hy : 0 < y)
    (hc : c ≤ -log r) (j : ℕ) :
    ∑ i ∈ range (j+1), charge D r y i j ≤
      margin D r * (y^((3:ℝ)/2)+y⁻¹*exp (-(c*j))) := by
  have h₀ := hr.1
  have h₁ := hr.2
  have hm : D ≤ margin D r := le_mul_of_one_le_right hD.le
    ((one_le_inv₀ (sub_pos.mpr h₁)).mpr (sub_le_self _ h₀.le))
  have he : ∑ i ∈ range j, charge D r y (i+1) j =
      D*(y^((3:ℝ)/2)*∑ i ∈ range j, r^i) := by
    rw [← sum_range_reflect (fun i => r^i) j,mul_sum,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [charge,entry,ite_eq_right (Nat.succ_ne_zero i)]
    rw [show j-(i+1) = j-1-i by omega]
  rw [sum_range_succ',he,mul_add (margin D r)]
  apply add_le_add
  · have hb := (summable_geometric_of_lt_one h₀.le h₁).sum_le_tsum (range j) fun _ _ => by positivity
    rw [tsum_geometric_of_lt_one h₀.le h₁] at hb
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (by positivity)) hD.le).trans_eq
      (by unfold margin; ring)
  simp only [charge,entry,Nat.sub_zero]
  exact mul_le_mul hm (mul_le_mul_of_nonneg_left (rate_pow h₀ hc _) (by positivity))
    (by positivity) (hD.le.trans hm)

theorem charge_left (hD : 0 < D) (hr : r ∈ Set.Ioo (0:ℝ) 1) (hy : 0 < y)
    (hy' : y ≤ 1) (j : ℕ) :
    ∑ i ∈ range (j+1), charge D r y i j ≤ 2*margin D r*y⁻¹ := by
  have hc := Real.log_nonpos hr.1.le hr.2.le
  have he := charge_sum hD hr hy (neg_nonneg.mpr hc) j
  rw [zero_mul,neg_zero,Real.exp_zero,mul_one] at he
  have h : y^((3:ℝ)/2) ≤ y⁻¹ := (Real.rpow_le_one hy.le hy' (by norm_num)).trans
    ((one_le_inv₀ hy).mpr hy')
  linarith only [he,mul_le_mul_of_nonneg_left h (margin_pos hD hr.2).le]

theorem charge_right (hD : 0 < D) (hr : r ∈ Set.Ioo (0:ℝ) 1) (hy : 0 < y)
    (hc : c ≤ -log r) (hc' : 0 ≤ c) {K : ℕ}
    (hh : y⁻¹ ≤ y^((3:ℝ)/2)*exp (c*((K:ℝ)/2))) (j : ℕ) (hj : K ≤ 2*j) :
    ∑ i ∈ range (j+1), charge D r y i j ≤ 2*margin D r*y^((3:ℝ)/2) := by
  have h : y⁻¹*exp (-(c*j)) ≤ y^((3:ℝ)/2) := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    have hj' : (K:ℝ) ≤ 2*j := by exact_mod_cast hj
    exact hh.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (by linarith only [hj']) hc')) (by positivity))
  linarith only [charge_sum hD hr hy hc j,
    mul_le_mul_of_nonneg_left h (margin_pos hD hr.2).le]

theorem charge_bound (hD : 0 < D) (hr : r ∈ Set.Ioo (0:ℝ) 1) (hy : 0 < y)
    (hy' : y ≤ 1) (hc : c ≤ -log r) (hc' : 0 ≤ c) {K : ℕ} (hγ : c ≤ γ)
    (hh : y⁻¹ ≤ y^((3:ℝ)/2)*exp (c*((K:ℝ)/2))) (j : ℕ) :
    ∑ i ∈ range (j+1), charge D r y i j ≤
      2*margin D r*y^((3:ℝ)/2)*exp (γ*((j:ℤ)-K).natAbs) := by
  have hm := margin_pos hD hr.2
  by_cases hj : K ≤ 2*j
  · exact (charge_right hD hr hy hc hc' hh j hj).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_exp
        (mul_nonneg (hc'.trans hγ) (Nat.cast_nonneg _))))
  have hj' : (K:ℝ) ≤ 2*((j:ℤ)-K).natAbs := by
    exact_mod_cast (show K ≤ 2*((j:ℤ)-K).natAbs by omega)
  refine (charge_left hD hr hy hy' j).trans ?_
  rw [mul_assoc (2*margin D r)]
  exact mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul hγ (by linarith only [hj']) (by positivity) (hc'.trans hγ)))
    (by positivity))) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep
