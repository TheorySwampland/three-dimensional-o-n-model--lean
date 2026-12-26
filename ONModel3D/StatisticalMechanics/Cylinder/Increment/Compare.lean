module

public import ONModel3D.StatisticalMechanics.Cylinder.Increment.Overlap
public import ONModel3D.StatisticalMechanics.Cylinder.Increment.Cut

/-! Recovering the horizontal sum from a large square with a quantified band error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Increment

open MeasureTheory Filter
open Shape (widths)
open Angular (gap step)
open Direction (layerMean)
open scoped InnerProductSpace Topology

variable {N L : ℕ+} {β ρ A : ℝ} {j k : ℕ}

open Stiffness.Spectrum

variable {m n : ℕ} {a b : ℕ →₀ ℝ}

variable {M : ℕ} {c : ℝ}

theorem tail_point (hm : 0 < M) (hM : M ≤ L.val) {C v y : ℝ} (hC : 0 ≤ C)
    (hv : 0 ≤ v) (x : Square L) (h : |y| ≤ C * (Real.exp (-c * radius x)*8+v)) :
    y - weight M x * y ≤
      32*C/M * ((radius x : ℝ)*Real.exp (-c * radius x)) + C*v := by
  have hl := sub_nonneg.mpr (weight_le hm hM x)
  rw [← one_sub_mul]
  refine le_trans (mul_le_mul_of_nonneg_left ((le_abs_self y).trans h) hl) ?_
  rw [mul_add C, mul_add]
  refine add_le_add ?_ (mul_le_of_le_one_left (mul_nonneg hC hv)
    (sub_le_self _ (weight_nonneg _ _)))
  refine (mul_le_mul_of_nonneg_right (deficit_le hm x) (by positivity)).trans_eq ?_
  ring

theorem compare (hm : 0 < M) (hM : M ≤ L.val) {C v : ℝ} (hC : 0 ≤ C)
    (hc : 0 < c) (hv : 0 ≤ v)
    (h : ∀ x, |read N L β x a| ≤ C * (Real.exp (-c * radius x)*8+v)) :
    total N L β a - window N β (place (M := M) L) a ≤
      32*C/M * decaySum c + (L.val : ℝ)^2*(C*v) := by
  rw [total,window_weight,← Finset.sum_sub_distrib]
  refine le_trans (Finset.sum_le_sum fun x _ => tail_point hm hM hC hv x (h x)) ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,card_square]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (radius_decay L hc) (by positivity)) _

theorem compare_band (hm : 0 < M) (hM : M ≤ L.val) {C ε : ℝ} (hC : 0 < C)
    (hc : 0 < c) (hε : 0 < ε)
    (h : ∀ x, |read N L β x a| ≤ C * (Real.exp (-c * radius x)*8+ε/((L.val : ℝ)^2*C))) :
    total N L β a ≤ window N β (place (M := M) L) a + 32*C/M * decaySum c + ε := by
  have hL : 0 < (L.val : ℝ) := Nat.cast_pos.mpr L.pos
  have he := compare hm hM hC.le hc (by positivity) h
  rw [← mul_assoc,mul_div_cancel₀ _ (by positivity)] at he
  linarith only [he]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Increment
end
