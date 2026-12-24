module

public import ONModel3D.StatisticalMechanics.Stiffness.Twist.Direction

/-! A partition of unity over the lattice directions. The share of a direction
is proportional to the square of its phase increment and to the fourth power
of the level of the site. It varies by the inverse radius under one step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Twist

/-- The numerator of the share of a direction. -/
def gain (v : Dir) (x : Site) : ℝ := 1 + (level v x : ℝ)^4

theorem gain_pos (v : Dir) (x : Site) : 0 < gain v x := by
  unfold gain
  positivity

/-- The common denominator of the shares at momentum `k`. -/
def total (k : Momentum) (x : Site) : ℝ := ∑ v : Dir, ‖slope k v‖^2 * gain v x

/-- The share of a direction, without the square of its phase increment. -/
def share (k : Momentum) (v : Dir) (x : Site) : ℝ := gain v x / total k x

theorem term_le_total (k : Momentum) (v : Dir) (x : Site) :
    ‖slope k v‖^2 * gain v x ≤ total k x :=
  Finset.single_le_sum (f := fun v => ‖slope k v‖^2 * gain v x)
    (fun u _ => mul_nonneg (sq_nonneg _) (gain_pos u x).le) (Finset.mem_univ v)

theorem gain_le (v : Dir) (x : Site) : gain v x ≤ 17 * weight x ^ 4 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_level_le v x) 4
  rw [show |(level v x : ℝ)|^4 = (level v x : ℝ)^4 from (show Even 4 by decide).pow_abs _] at h
  have h1 : ‖x‖^4 ≤ weight x ^ 4 :=
    pow_le_pow_left₀ (norm_nonneg x) (le_add_of_nonneg_left zero_le_one) 4
  have h2 : 1 ≤ weight x ^ 4 := one_le_pow₀ (one_le_weight x)
  unfold gain
  nlinarith only [h, h1, h2]

private theorem pick (a b : ℝ) (h : |a| / 2 ≤ |b| ) : a^4 / 16 ≤ b^4 := by
  have h1 := pow_le_pow_left₀ (by positivity) h 4
  rw [(show Even 4 by decide).pow_abs, div_pow, (show Even 4 by decide).pow_abs] at h1
  linarith only [h1]

theorem momentum_le_total {k : Momentum} (hk : k ∈ zone) (x : Site) :
    ‖k‖^2 * weight x ^ 4 ≤ 2048 * total k x := by
  obtain ⟨a,_,ha⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 3))
    Finset.univ_nonempty (fun i => ‖k i‖₊)
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 3))
    Finset.univ_nonempty (fun i => ‖x i‖₊)
  have hka : ‖k‖ = |k a| := by rw [Pi.norm_def, ha, coe_nnNorm, Real.norm_eq_abs]
  have hxj : ‖x‖ = |(x j : ℝ)| := by rw [Pi.norm_def, hj, coe_nnNorm, Int.norm_eq_abs]
  have hz : ‖k‖ / 2 ≤ ‖slope k (a,a)‖ := hka ▸ slope_axis_lower hk a
  have hw : weight x ^ 4 ≤ 8 * (1 + ‖x‖^4) := by
    unfold weight
    nlinarith only [sq_nonneg (‖x‖ - 1), sq_nonneg (‖x‖^2 - 1), sq_nonneg (‖x‖^2 - ‖x‖),
      norm_nonneg x]
  obtain ⟨v,h1,h2⟩ : ∃ v : Dir, ‖k‖ / 4 ≤ ‖slope k v‖ ∧ ‖x‖ / 2 ≤ |(level v x : ℝ)| := by
    have hn := norm_nonneg k
    have hd (i : Fin 3) : |(level (i,i) x : ℝ)| = 2 * |(x i : ℝ)| := by
      rw [level, ← two_mul, Int.cast_mul, abs_mul]
      norm_num
    by_cases h0 : ‖x‖ / 4 ≤ |(x a : ℝ)|
    · exact ⟨(a,a), by linarith only [hz,hn], by rw [hd]; linarith only [h0]⟩
    have hne : a ≠ j := by
      rintro rfl
      exact h0 (by rw [hxj]; linarith only [abs_nonneg (x a : ℝ)])
    have hs := slope_axis_le k hne
    by_cases h3 : ‖k‖ / 4 ≤ ‖slope k (j,j)‖
    · exact ⟨(j,j), h3, by rw [hd, ← hxj]; linarith only [norm_nonneg x]⟩
    · refine ⟨(a,j), by linarith only [hs,hz,h3], ?_⟩
      have h4 := abs_sub_abs_le_abs_sub (x j : ℝ) (-(x a : ℝ))
      rw [abs_neg, sub_neg_eq_add, add_comm (x j : ℝ), ← hxj] at h4
      rw [level, Int.cast_add]
      linarith only [h0, h4, norm_nonneg x]
  have h3 : (‖k‖/4)^2 ≤ ‖slope k v‖^2 := pow_le_pow_left₀ (by positivity) h1 2
  have h4 : (1 + ‖x‖^4) / 16 ≤ gain v x := by
    have := pick ‖x‖ (level v x) (by rwa [abs_of_nonneg (norm_nonneg x)])
    unfold gain
    linarith only [this]
  have h5 := (mul_le_mul h3 h4 (by positivity) (sq_nonneg _)).trans (term_le_total k v x)
  have h6 := mul_le_mul_of_nonneg_left hw (sq_nonneg ‖k‖)
  linarith only [h5, h6]

theorem total_pos {k : Momentum} (hk : k ∈ zone) (h0 : k ≠ 0) (x : Site) : 0 < total k x := by
  have h1 := momentum_le_total hk x
  have h2 : 0 < ‖k‖^2 * weight x ^ 4 :=
    mul_pos (pow_pos (norm_pos_iff.mpr h0) 2) (pow_pos (weight_pos x) 4)
  linarith only [h1, h2]

theorem sum_share {k : Momentum} (hk : k ∈ zone) (h0 : k ≠ 0) (x : Site) :
    ∑ v : Dir, ‖slope k v‖^2 * share k v x = 1 := by
  simp only [share, ← mul_div_assoc]
  rw [← Finset.sum_div]
  exact div_self (total_pos hk h0 x).ne'

theorem share_nonneg (k : Momentum) (v : Dir) (x : Site) : 0 ≤ share k v x :=
  div_nonneg (gain_pos v x).le (Finset.sum_nonneg fun u _ =>
    mul_nonneg (sq_nonneg _) (gain_pos u x).le)

/-- A share is at most of the order of the fourth power of its relative level. -/
theorem share_le {k : Momentum} (hk : k ∈ zone) (h0 : k ≠ 0) (v : Dir) (x : Site) :
    ‖k‖^2 * share k v x ≤ 2048 * gain v x / weight x ^ 4 := by
  rw [share, ← mul_div_assoc, div_le_div_iff₀ (total_pos hk h0 x) (pow_pos (weight_pos x) 4)]
  have h := mul_le_mul_of_nonneg_right (momentum_le_total hk x) (gain_pos v x).le
  linarith only [h]

theorem share_le_const {k : Momentum} (hk : k ∈ zone) (h0 : k ≠ 0) (v : Dir) (x : Site) :
    ‖k‖^2 * share k v x ≤ 34816 := by
  refine (share_le hk h0 v x).trans ((div_le_iff₀ (pow_pos (weight_pos x) 4)).mpr ?_)
  linarith only [gain_le v x]

theorem gain_step (u v : Dir) (x : Site) :
    |gain u (x + vec v) - gain u x| ≤ 240 * weight x ^ 3 := by
  have ha := abs_level_le u x
  have hb : |((level u (vec v) : ℤ) : ℝ)| ≤ 2 := by exact_mod_cast abs_level_vec_le u v
  have hw : 2 * ‖x‖ ≤ 2 * weight x :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) zero_le_two
  have h1 := one_le_weight x
  rw [gain, gain, level_add, Int.cast_add]
  generalize (level u x : ℝ) = a at *
  generalize ((level u (vec v) : ℤ) : ℝ) = b at *
  generalize weight x = w at *
  have ha' : |a| ≤ 2 * w := ha.trans hw
  have he : 1 + (a + b)^4 - (1 + a^4) = b * (4 * a^3 + 6 * a^2 * b + 4 * a * b^2 + b^3) := by ring
  have hw0 : 0 ≤ w := zero_le_one.trans h1
  have h3 : |4 * a^3 + 6 * a^2 * b + 4 * a * b^2 + b^3| ≤ 120 * w^3 := by
    have t1 : |4 * a^3| ≤ 32 * w^3 := by
      rw [abs_mul, abs_pow, abs_of_pos (four_pos (α := ℝ))]
      nlinarith only [pow_le_pow_left₀ (abs_nonneg a) ha' 3]
    have t2 : |6 * a^2 * b| ≤ 48 * w^3 := by
      rw [abs_mul, abs_mul, abs_pow, abs_of_pos (show (0:ℝ) < 6 by norm_num)]
      have h2 := pow_le_pow_left₀ (abs_nonneg a) ha' 2
      have h3 := mul_le_mul h2 hb (abs_nonneg b) (by positivity)
      have h4 : w^2 ≤ w^3 := pow_le_pow_right₀ h1 (by norm_num)
      linarith only [h3, h4]
    have t3 : |4 * a * b^2| ≤ 32 * w^3 := by
      rw [abs_mul, abs_mul, abs_pow, abs_of_pos (four_pos (α := ℝ))]
      have h2 := mul_le_mul ha' (pow_le_pow_left₀ (abs_nonneg b) hb 2) (by positivity) (by positivity)
      have h4 : w ≤ w^3 := by simpa using pow_le_pow_right₀ h1 (show 1 ≤ 3 by norm_num)
      linarith only [h2, h4]
    have t4 : |b^3| ≤ 8 * w^3 := by
      rw [abs_pow]
      have h2 := pow_le_pow_left₀ (abs_nonneg b) hb 3
      have h4 : 1 ≤ w^3 := one_le_pow₀ h1
      linarith only [h2, h4]
    refine (abs_add_le _ _).trans ?_
    have q1 := abs_add_le (4 * a^3 + 6 * a^2 * b) (4 * a * b^2)
    have q2 := abs_add_le (4 * a^3) (6 * a^2 * b)
    linarith only [t1, t2, t3, t4, q1, q2]
  rw [he, abs_mul]
  refine (mul_le_mul hb h3 (abs_nonneg _) zero_le_two).trans_eq ?_
  ring

theorem total_step {k : Momentum} (v : Dir) (x : Site) :
    |total k (x + vec v) - total k x| ≤ 19440 * (‖k‖^2 * weight x ^ 3) := by
  rw [total, total, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hi (u : Dir) : |‖slope k u‖^2 * gain u (x + vec v) - ‖slope k u‖^2 * gain u x| ≤
      2160 * (‖k‖^2 * weight x ^ 3) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
    have h := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_slope_le k u) 2)
      (gain_step u v x) (abs_nonneg _) (by positivity)
    linarith only [h]
  refine (Finset.sum_le_sum fun u _ => hi u).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- The constant in the variation of the shares. -/
def stepConst : ℝ := 32768 * (240 + 34816 * 19440)

theorem share_step {k : Momentum} (hk : k ∈ zone) (h0 : k ≠ 0) (v : Dir) (x : Site) :
    ‖k‖^2 * |share k v (x + vec v) - share k v x| ≤ stepConst / weight x := by
  have hT := total_pos hk h0 x
  have hT' := total_pos hk h0 (x + vec v)
  have hw := weight_pos x
  have hw' := weight_pos (x + vec v)
  have hK : ‖k‖^2 * weight x ^ 4 ≤ 32768 * total k (x + vec v) := by
    have h1 := pow_le_pow_left₀ hw.le (weight_le_step v x) 4
    have h2 := momentum_le_total hk (x + vec v)
    have h3 := mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖k‖)
    linarith only [h2, h3]
  have he : share k v (x + vec v) - share k v x =
      ((gain v (x + vec v) - gain v x) +
        share k v x * (total k x - total k (x + vec v))) / total k (x + vec v) := by
    rw [share, share]
    field_simp
    ring
  have h1 := gain_step v v x
  have h2 := mul_le_mul (share_le_const hk h0 v x) (total_step (k := k) v x) (abs_nonneg _)
    (by norm_num)
  rw [abs_sub_comm] at h2
  have h3 : ‖k‖^2 * |(gain v (x + vec v) - gain v x) +
      share k v x * (total k x - total k (x + vec v))| ≤
        (240 + 34816 * 19440) * (‖k‖^2 * weight x ^ 3) := by
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (sq_nonneg _)).trans ?_
    rw [mul_add, abs_mul, abs_of_nonneg (share_nonneg k v x)]
    have h4 := mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖k‖)
    linarith only [h2, h4]
  rw [he, abs_div, abs_of_pos hT', ← mul_div_assoc, div_le_div_iff₀ hT' hw]
  have h5 := mul_le_mul_of_nonneg_right h3 hw.le
  have h6 := mul_le_mul_of_nonneg_left hK (show (0:ℝ) ≤ 240 + 34816 * 19440 by norm_num)
  refine h5.trans (Eq.trans_le ?_ (h6.trans_eq ?_))
  · ring
  · rw [stepConst]
    ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Twist
end
