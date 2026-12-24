module

public import ONModel3D.StatisticalMechanics.Stiffness.Twist.Summation
public import ONModel3D.StatisticalMechanics.Stiffness.Twist.Cutoff
public import ONModel3D.StatisticalMechanics.Stiffness.Twist.Decay

/-! The transform with the triangular cutoff is the average of the kernel over
pairs of sites of a cube. The quadratic form therefore bounds it uniformly in
the size of the cube and in the momentum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Twist

open scoped ComplexConjugate
open IsPositive (corner card_corner)

private theorem card_line (n : ℕ) (t : ℤ) :
    (((Finset.Ico (0:ℤ) ((n+1 : ℕ):ℤ)).filter fun s => s + t ∈ Finset.Ico (0:ℤ) ((n+1 : ℕ):ℤ)).card : ℝ) =
      (n+1) * tent n t := by
  have he : ((Finset.Ico (0:ℤ) ((n+1 : ℕ):ℤ)).filter fun s => s + t ∈ Finset.Ico (0:ℤ) ((n+1 : ℕ):ℤ)) =
      Finset.Ico (max 0 (-t)) (min ((n+1 : ℕ):ℤ) (((n+1 : ℕ):ℤ) - t)) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_Ico]
    omega
  have h1 : min ((n+1 : ℕ):ℤ) (((n+1 : ℕ):ℤ) - t) - max 0 (-t) = ((n+1 : ℕ):ℤ) - |t| := by
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h]; omega
    · rw [abs_of_nonpos h]; omega
  have hn : (0:ℝ) < n + 1 := by positivity
  rw [he, Int.card_Ico, h1, ← Int.cast_natCast, Int.toNat_eq_max, tent, mul_max_of_nonneg _ _ hn.le,
    mul_zero, max_comm]
  push_cast
  congr 1
  field_simp

theorem card_overlap (n : ℕ) (x : Site) :
    (((corner (n+1)).filter fun y => y + x ∈ corner (n+1)).card : ℝ) = (n+1)^3 * fejer n x := by
  have he : ((corner (n+1)).filter fun y => y + x ∈ corner (n+1)) = Fintype.piFinset fun i =>
      (Finset.Ico (0:ℤ) ((n+1 : ℕ):ℤ)).filter fun s => s + x i ∈ Finset.Ico (0:ℤ) ((n+1 : ℕ):ℤ) := by
    ext y
    simp only [corner, Finset.mem_filter, Fintype.mem_piFinset, Pi.add_apply, forall_and]
  rw [he, Fintype.card_piFinset, Nat.cast_prod, Finset.prod_congr rfl fun i _ => card_line n (x i),
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, fejer]

theorem sum_corner_sub (n : ℕ) (φ : Site → ℂ) :
    ∑ y ∈ corner (n+1), ∑ z ∈ corner (n+1), φ (z - y) =
      ((n+1 : ℝ) : ℂ)^3 * ∑ x ∈ cube (n+1), (fejer n x : ℂ) * φ x := by
  have h1 (y : Site) (hy : y ∈ corner (n+1)) : ∑ z ∈ corner (n+1), φ (z - y) =
      ∑ x ∈ cube (n+1), if y + x ∈ corner (n+1) then φ x else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij' (fun z _ => z - y) (fun x _ => y + x) (fun z hz => ?_)
      (fun x hx => (Finset.mem_filter.mp hx).2) (fun z _ => add_sub_cancel _ _)
      (fun x _ => add_sub_cancel_left _ _) fun z _ => rfl
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨fun i => ?_, fun i => ?_⟩, by
      rwa [add_sub_cancel]⟩
    all_goals
      have h2 := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hz i)
      have h3 := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hy i)
      simp only [Pi.sub_apply]
      omega
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  congr 1
  have h2 := congrArg (fun r : ℝ => (r : ℂ)) (card_overlap n x)
  push_cast at h2 ⊢
  exact h2

theorem transform_corner (K : Site → ℝ) (n : ℕ) (k : Momentum) :
    ((n+1 : ℝ) : ℂ)^3 * transform K (fejer n) k =
      ∑ y ∈ corner (n+1), ∑ z ∈ corner (n+1), (K (z - y) : ℂ) * (conj (wave k y) * wave k z) := by
  have h : transform K (fejer n) k = ∑ x ∈ cube (n+1), (fejer n x : ℂ) * ((K x : ℂ) * wave k x) := by
    refine (tsum_eq_sum fun x hx => ?_).trans (Finset.sum_congr rfl fun x _ => ?_)
    · rw [mem_cube, not_le] at hx
      push_cast at hx
      rw [fejer_eq_zero hx.le, zero_mul, Complex.ofReal_zero, zero_mul]
    · push_cast
      ring
  rw [h, ← sum_corner_sub n fun x => (K x : ℂ) * wave k x]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
  rw [sub_eq_add_neg, wave_add, wave_neg]
  ring

/-- A bounded real form bounds the averaged transform at every momentum. -/
theorem norm_transform_fejer_le {K : Site → ℝ} {A : ℝ}
    (h : ∀ (S : Finset Site) (f g : Site → ℝ), |∑ x ∈ S, ∑ y ∈ S, f x * g y * K (y - x)| ≤
      A * (Real.sqrt (∑ x ∈ S, f x^2) * Real.sqrt (∑ y ∈ S, g y^2))) (n : ℕ) (k : Momentum) :
    ‖transform K (fejer n) k‖ ≤ 4 * A := by
  let Q := corner (n+1)
  have hA : 0 ≤ A := by simpa using (abs_nonneg _).trans (h {0} (fun _ => 1) fun _ => 1)
  have hQ : (Q.card : ℝ) = (n+1)^3 := by rw [card_corner]; push_cast; rfl
  have hn : (0:ℝ) < (n+1)^3 := by positivity
  have hb (f g : Site → ℝ) (hf : ∀ x, |f x| ≤ 1) (hg : ∀ x, |g x| ≤ 1) :
      |∑ x ∈ Q, ∑ y ∈ Q, f x * g y * K (y - x)| ≤ A * (n+1)^3 := by
    have h1 (f : Site → ℝ) (hf : ∀ x, |f x| ≤ 1) : ∑ x ∈ Q, f x^2 ≤ (n+1)^3 := by
      refine (Finset.sum_le_sum fun x _ => (sq_le_one_iff_abs_le_one _).mpr (hf x)).trans_eq ?_
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, hQ]
    refine (h Q f g).trans (mul_le_mul_of_nonneg_left ?_ hA)
    refine (mul_le_mul (Real.sqrt_le_sqrt (h1 f hf)) (Real.sqrt_le_sqrt (h1 g hg))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hn.le)
  have hr (x) : |(wave k x).re| ≤ 1 := (Complex.abs_re_le_norm _).trans_eq (norm_wave k x)
  have hi (x) : |(wave k x).im| ≤ 1 := (Complex.abs_im_le_norm _).trans_eq (norm_wave k x)
  have b1 := hb _ _ hr hr
  have b2 := hb _ _ hi hi
  have b3 := hb _ _ hr hi
  have b4 := hb _ _ hi hr
  have he := transform_corner K n k
  have h1 : (∑ y ∈ Q, ∑ z ∈ Q, (K (z - y) : ℂ) * (conj (wave k y) * wave k z)).re =
      ∑ x ∈ Q, ∑ y ∈ Q, (wave k x).re * (wave k y).re * K (y - x) +
        ∑ x ∈ Q, ∑ y ∈ Q, (wave k x).im * (wave k y).im * K (y - x) := by
    simp only [Complex.re_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
    rw [Complex.re_ofReal_mul, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have h2 : (∑ y ∈ Q, ∑ z ∈ Q, (K (z - y) : ℂ) * (conj (wave k y) * wave k z)).im =
      ∑ x ∈ Q, ∑ y ∈ Q, (wave k x).re * (wave k y).im * K (y - x) -
        ∑ x ∈ Q, ∑ y ∈ Q, (wave k x).im * (wave k y).re * K (y - x) := by
    simp only [Complex.im_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
    rw [Complex.im_ofReal_mul, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have h3 := Complex.norm_le_abs_re_add_abs_im
    (∑ y ∈ Q, ∑ z ∈ Q, (K (z - y) : ℂ) * (conj (wave k y) * wave k z))
  rw [h1, h2] at h3
  have h4 := congrArg norm he
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ n+1)] at h4
  refine le_of_mul_le_mul_left ?_ hn
  rw [h4]
  refine h3.trans ?_
  have t1 := abs_add_le (∑ x ∈ Q, ∑ y ∈ Q, (wave k x).re * (wave k y).re * K (y - x))
    (∑ x ∈ Q, ∑ y ∈ Q, (wave k x).im * (wave k y).im * K (y - x))
  have t2 := abs_sub (∑ x ∈ Q, ∑ y ∈ Q, (wave k x).re * (wave k y).im * K (y - x))
    (∑ x ∈ Q, ∑ y ∈ Q, (wave k x).im * (wave k y).re * K (y - x))
  linarith only [b1, b2, b3, b4, t1, t2]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Twist
end
