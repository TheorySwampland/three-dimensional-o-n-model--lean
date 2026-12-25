module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Order

/-! One report in the generating functions corrected to a finite order: the noise, the
drift and a cubic remainder. The formal part of positive/change.md (3), positive/companion.md (3)
and positive/single.md (5), for one or two sides at once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder

open Finset Table.Partition Table.Partition.Series

variable {J : Type} [Fintype J] [DecidableEq J] (p : Finset J → Prop) [DecidablePred p]

/-- The logarithm of the generating function moves by this amount. -/
def Move.shift (d : Move J) : Series J ℝ := const d.θ * d.b

/-- The exponent of the correction, without the irrelevant value at the empty set. -/
def Move.exponent (d : Move J) : Series J ℝ := -cut p (loga d.shift - 1)

theorem order_shift : Order 1 fun d : Move J => d.shift := by
  have h := order_theta.mul (order_b (J := J))
  exact h

theorem shift_empty (d : Move J) : d.shift ∅ = 0 := by
  rw [Move.shift, const_mul_apply, d.start, mul_zero]

theorem expo_exponent (d : Move J) :
    expo (-cut p (loga (const d.θ * d.b))) = expo (d.exponent p) := by
  ext B
  refine expo_congr fun A _ hA => ?_
  simp only [Move.exponent, Move.shift, Series.neg_apply, cut, Series.sub_apply, Series.one_apply,
    hA.ne_empty, ite_false, sub_zero]

omit [Fintype J] in
theorem const_half : (const (1/2) : Series J ℝ) * 2 = 1 := by
  rw [show (2 : Series J ℝ) = const 2 from (map_ofNat const 2).symm, ← map_mul]
  norm_num

theorem order_R : Order 1 fun d : Move J => d.R p := order_b.cut p

/-- The exponent to the second order. -/
theorem order_exponent (hp : Hereditary p) : Order 3 fun d : Move J => d.exponent p -
    (-(const d.θ * d.R p) + const (1/2) * (const d.θ * const d.θ * cut p (d.R p * d.R p))) := by
  have h := (order_parted (fun k => (-1) ^ (k-1) * ((k-1).factorial : ℝ)) (shift_empty (J := J))
    order_shift).cut p |>.neg
  refine h.congr fun d => ?_
  have h1 : loga d.shift = parted (fun k => (-1) ^ (k-1) * ((k-1).factorial : ℝ)) d.shift := rfl
  have h2 : cut p (d.shift * d.shift) = const d.θ * const d.θ * cut p (d.R p * d.R p) := by
    have h3 : d.shift * d.shift = const (d.θ * d.θ) * (d.b * d.b) := by
      rw [Move.shift, map_mul]; ring
    rw [h3, cut_const_mul, cut_square hp, map_mul]
    rfl
  have h4 : cut p d.shift = const d.θ * d.R p := cut_const_mul p _ _
  have h5 : (const ((-1:ℝ) ^ (2-1) * ((2-1).factorial : ℝ) / 2) : Series J ℝ) = -const (1/2) := by
    rw [← map_neg]; norm_num
  have h6 : (const ((-1:ℝ) ^ (0-1) * ((0-1).factorial : ℝ)) : Series J ℝ) = 1 := by
    rw [← map_one const]; norm_num
  simp only [h5, h6]
  rw [← h1, Move.exponent]
  have h8 : loga d.shift - (1 + 1 * d.shift + -const (1/2) * (d.shift * d.shift)) =
      (loga d.shift - 1) + (-d.shift + const (1/2) * (d.shift * d.shift)) := by ring
  rw [h8, cut_add, cut_add, cut_neg, cut_const_mul, h2, h4]
  ring

theorem exponent_empty (d : Move J) : d.exponent p ∅ = 0 := by
  have h : (loga d.shift - 1 : Series J ℝ) ∅ = 0 := by
    rw [Series.sub_apply, loga, Fintype.sum_unique, parts_empty, Series.one_apply]
    have h1 : ∏ A ∈ (∅ : Finset (Finset J)), d.shift A = 1 := prod_empty
    simp [h1]
  rw [Move.exponent, Series.neg_apply, cut, h, ite_self, _root_.neg_zero]

theorem order_exponent_one (hp : Hereditary p) : Order 1 fun d : Move J => d.exponent p := by
  have h1 : Order 1 fun d : Move J => const d.θ * d.R p := order_theta.mul (order_R p)
  have h2 : Order 2 fun d : Move J => cut p (d.R p * d.R p) := ((order_R p).mul (order_R p)).cut p
  have h3 : Order 0 fun _ : Move J => const (1/2) := order_const (C := 1) fun d => by norm_num
  have h4 : Order 1 fun d : Move J =>
      const (1/2) * (const d.θ * const d.θ * cut p (d.R p * d.R p)) :=
    (h3.mul ((order_theta.mul order_theta).mul h2)).mono (by norm_num)
  have h5 := ((order_exponent p hp).mono (by norm_num : 1 ≤ 3)).add (h1.neg.add h4)
  refine h5.congr fun d => ?_
  ring

/-- The correcting factor to the second order. -/
theorem order_factor (hp : Hereditary p) : Order 3 fun d : Move J => expo (d.exponent p) -
    (1 - const d.θ * d.R p + const (1/2) * (const d.θ * const d.θ *
      (cut p (d.R p * d.R p) + d.R p * d.R p))) := by
  have h1 := order_parted (fun _ => 1) (exponent_empty (J := J) p) (order_exponent_one p hp)
  have h2 := order_exponent p hp
  have h3 : Order 0 fun _ : Move J => const (1/2) := order_const (C := 1) fun d => by norm_num
  have h4 : Order 1 fun d : Move J => const d.θ * d.R p := order_theta.mul (order_R p)
  have h5 : Order 2 fun d : Move J =>
      const (1/2) * (const d.θ * const d.θ * cut p (d.R p * d.R p)) :=
    h3.mul ((order_theta.mul order_theta).mul (((order_R p).mul (order_R p)).cut p))
  have h6 : Order 2 fun d : Move J => d.exponent p + const d.θ * d.R p := by
    refine ((h2.mono (by norm_num : 2 ≤ 3)).add h5).congr fun d => ?_
    ring
  have h7 := h3.mul (h6.mul ((order_exponent_one p hp).sub h4))
  refine ((h1.add h2).add h7).congr fun d => ?_
  rw [expo_eq_parted, map_one]
  ring

/-- One report moves the corrected table by the noise and the drift, up to a cubic
remainder with a constant which depends only on the number of the slots. -/
theorem step_bound (hp : Hereditary p) : ∃ C, 0 ≤ C ∧ ∀ d : Move J,
    ell (d.next p - (d.Γ + const d.ε * d.H p - d.X p)) ≤ C * (d.e ^ 3 * d.s) := by
  let F : Move J → Series J ℝ := fun d => expo (d.exponent p) -
    (1 - const d.θ * d.R p + const (1/2) * (const d.θ * const d.θ *
      (cut p (d.R p * d.R p) + d.R p * d.R p)))
  let W : Move J → Series J ℝ := fun d => const (1/2) * (d.R p * d.R p + cut p (d.R p * d.R p))
  let A : Move J → Series J ℝ := fun d =>
    F d + const (d.θ^2 - 1) * W d - const (d.θ - d.ε) * d.R p
  let B : Move J → Series J ℝ := fun d =>
    F d * const d.θ + const (d.θ - d.ε) - const (d.θ^2 - 1) * d.R p +
      const d.θ * const d.θ * const d.θ * W d
  have hF : Order 3 F := order_factor p hp
  have hR2 := (order_R p).mul (order_R (J := J) p)
  have hW : Order 2 W := (order_const (k := 0) (C := 1) fun d => by norm_num).mul
    (hR2.add (hR2.cut p))
  have hA : Order 3 A := (hF.add (order_theta_sq.mul hW)).sub (order_theta_sub.mul (order_R p))
  have hB : Order 2 B := ((((hF.mul order_theta).mono (by norm_num)).add order_theta_sub).sub
    (order_theta_sq.mul (order_R p))).add (((order_theta.mul order_theta).mul order_theta).mul hW)
  obtain ⟨a,ha⟩ := order_iff.mp hA
  obtain ⟨b,hb⟩ := order_iff.mp hB
  refine ⟨|a| + |b|, by positivity, fun d => ?_⟩
  have h1 : d.next p - (d.Γ + const d.ε * d.H p - d.X p) = A d * d.Γ + B d * d.h := by
    rw [Move.next, expo_exponent, Move.X, Move.H]
    simp only [A, B, F, W, map_sub, map_one, map_pow]
    linear_combination (d.Γ * d.R p ^ 2) * const_half (J := J)
  rw [h1]
  have he := d.e_nonneg
  have hs := d.s_nonneg
  calc ell (A d * d.Γ + B d * d.h) ≤ ell (A d) * ell d.Γ + ell (B d) * ell d.h :=
        (ell_add_le _ _).trans (add_le_add (ell_mul_le _ _) (ell_mul_le _ _))
    _ ≤ (|a| * d.e^3) * d.s + (|b| * d.e^2) * (d.e * d.s) := by
        refine add_le_add (mul_le_mul ?_ d.size_table (ell_nonneg _) (by positivity))
          (mul_le_mul ?_ d.size_h (ell_nonneg _) (by positivity))
        · exact (ha d).trans (mul_le_mul_of_nonneg_right (le_abs_self a) (by positivity))
        · exact (hb d).trans (mul_le_mul_of_nonneg_right (le_abs_self b) (by positivity))
    _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder
end
