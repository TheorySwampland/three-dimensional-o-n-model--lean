module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Toll.Mass

/-! Pay a unit increment in the normalized moment. Linear growth of the normalization keeps the total price polynomial in the number of observations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Toll

open Finset PowerSeries WordJet
open scoped Classical

variable {Ω : Type} [Fintype Ω] {q : Ω → ℝ} {p k : ℕ} {M t : ℝ}

theorem grow (hq : ∀ x, 0 ≤ q x) (ht : 0 < t) (a b : Ω → ℝ)
    (ha : ∑ x, q x * |a x|^p ≤ t^p * M)
    (he : ∑ x, q x * |b x - a x|^p ≤ M) :
    ∑ x, q x * |b x|^p ≤ (t+1)^p * M := by
  have hp : 0 < t + 1 := by positivity
  have hn : ∑ x, q x * |a x / t|^p ≤ M := by
    simp only [abs_div,abs_of_pos ht,div_pow,← mul_div_assoc,← sum_div]
    exact (div_le_iff₀' (pow_pos ht _)).mpr ha
  have hh (x : Ω) : (t+1) * |b x / (t+1)|^p ≤
      t * |a x / t|^p + |b x - a x|^p := by
    have h := Probe.average (q := fun i : Bool => if i then t else 1)
      (a := fun i => if i then a x / t else b x - a x) (b := t+1) (c := b x/(t+1))
      (by intro i; split <;> positivity)
      (by simp)
      (by simp only [Fintype.sum_bool,ite_true,ite_false,Bool.false_eq_true,one_mul]
          field_simp
          ring) p
    simpa only [Fintype.sum_bool,ite_true,ite_false,Bool.false_eq_true,one_mul] using h
  have hw : ∑ x, q x * |b x/(t+1)|^p ≤ M := by
    apply (mul_le_mul_iff_right₀ hp).mp
    rw [add_mul t 1 M,one_mul,mul_sum]
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hn ht.le) he)
    rw [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    rw [mul_left_comm,mul_left_comm t,← mul_add]
    exact mul_le_mul_of_nonneg_left (hh x) (hq x)
  simp only [abs_div,abs_of_pos hp,div_pow,← mul_div_assoc,← sum_div] at hw
  exact (div_le_iff₀' (pow_pos hp _)).mp hw

theorem plus (hq : ∀ x, 0 ≤ q x) {a b : Ω → ℝ} {N : ℝ}
    (ha : ∑ x, q x * |a x|^p ≤ M)
    (hb : ∑ x, q x * |b x|^p ≤ N) :
    ∑ x, q x * |a x + b x|^p ≤ (2:ℝ)^p * (M + N) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add ha hb) (by positivity))
  rw [← sum_add_distrib,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_add,mul_left_comm]
  refine mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (abs_nonneg _) (abs_add_le ..) p).trans ?_) (hq x)
  cases p with
  | zero => norm_num
  | succ p =>
    exact (add_pow_le (abs_nonneg _) (abs_nonneg _) (p+1)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_succ p)) (by positivity))

theorem minus (hq : ∀ x, 0 ≤ q x) {a b : Ω → ℝ} {N : ℝ}
    (ha : ∑ x, q x * |a x|^p ≤ M)
    (hb : ∑ x, q x * |b x|^p ≤ N) :
    ∑ x, q x * |a x - b x|^p ≤ (2:ℝ)^p * (M + N) := by
  simp only [sub_eq_add_neg]
  exact plus (b := fun x => -b x) hq ha (by simpa only [abs_neg] using hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Toll
end
