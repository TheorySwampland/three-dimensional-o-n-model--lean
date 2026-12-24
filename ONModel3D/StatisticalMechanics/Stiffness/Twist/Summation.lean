module

public import ONModel3D.StatisticalMechanics.Stiffness.Twist.Partition
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-! Summation by parts for a lattice kernel of the critical decay order. Its
transform with a finitely supported cutoff equals an absolutely convergent
sum with one more inverse power of the radius, uniformly in the cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Twist

open scoped ComplexConjugate

/-- Inverse cubic decay, and one more power for increments across a level. -/
structure IsTame (K : Site → ℝ) (C : ℝ) : Prop where
  decay : ∀ x, |K x| * weight x ^ 3 ≤ C
  step : ∀ v x, |K (x + vec v) - K x| * (1 + |(level v x : ℝ)|)^4 ≤ C

variable {K W : Site → ℝ} {C : ℝ} {k : Momentum}

theorem IsTame.nonneg (h : IsTame K C) : 0 ≤ C :=
  (mul_nonneg (abs_nonneg _) (pow_nonneg (weight_pos 0).le 3)).trans (h.decay 0)

/-- The transform of a kernel with a cutoff. -/
def transform (K W : Site → ℝ) (k : Momentum) : ℂ := ∑' x, ((W x * K x : ℝ) : ℂ) * wave k x

/-- The part of the kernel assigned to one direction. -/
def portion (K W : Site → ℝ) (k : Momentum) (v : Dir) (x : Site) : ℝ := W x * K x * share k v x

/-- The summand after summation by parts. -/
def piece (K W : Site → ℝ) (k : Momentum) (x : Site) : ℂ :=
  ∑ v : Dir, conj (slope k v) *
    (((portion K W k v (x + vec v) - portion K W k v x : ℝ) : ℂ) * wave k x)

theorem tsum_shift {f : Site → ℝ} (hf : f.support.Finite) (k : Momentum) (v : Dir) :
    ∑' x, ((f (x + vec v) - f x : ℝ) : ℂ) * wave k x =
      slope k v * ∑' x, (f x : ℂ) * wave k x := by
  have h0 : Summable fun x => (f x : ℂ) * wave k x :=
    summable_of_hasFiniteSupport (hf.subset fun x hx => by
      rw [Function.mem_support] at hx ⊢
      exact fun h => hx (by rw [h, Complex.ofReal_zero, zero_mul]))
  have he (x : Site) : (f (x + vec v) : ℂ) * wave k x =
      wave k (-vec v) * ((f (x + vec v) : ℂ) * wave k (x + vec v)) := by
    rw [wave_add]
    have h : wave k (-vec v) * wave k (vec v) = 1 := by
      rw [← wave_add, neg_add_cancel, wave_zero]
    linear_combination (-(f (x + vec v) : ℂ) * wave k x) * h
  have hs := (Equiv.addRight (vec v)).summable_iff.mpr h0
  have ht := (Equiv.addRight (vec v)).tsum_eq fun x => (f x : ℂ) * wave k x
  have h1 : Summable fun x => (f (x + vec v) : ℂ) * wave k x :=
    (hs.mul_left (wave k (-vec v))).congr fun x => (he x).symm
  have h2 : ∑' x, (f (x + vec v) : ℂ) * wave k x =
      wave k (-vec v) * ∑' x, (f x : ℂ) * wave k x := by
    rw [← ht, ← tsum_mul_left]
    exact tsum_congr he
  simp only [Complex.ofReal_sub, sub_mul]
  rw [h1.tsum_sub h0, h2, slope]
  ring

theorem support_shift {f : Site → ℝ} (hf : f.support.Finite) (v : Dir) :
    (fun x => f (x + vec v) - f x).support.Finite := by
  refine ((hf.preimage (add_left_injective (vec v)).injOn).union hf).subset fun x hx => ?_
  by_contra h
  rw [Set.mem_union, not_or, Set.mem_preimage, Function.notMem_support, Function.notMem_support] at h
  exact hx (by simp only [h.1, h.2, sub_zero])

theorem portion_support (hW : W.support.Finite) (k : Momentum) (v : Dir) :
    (portion K W k v).support.Finite :=
  hW.subset fun x hx h => hx (by simp only [portion, h, zero_mul])

/-- Summation by parts distributed over the directions. -/
theorem transform_eq (hk : k ∈ zone) (h0 : k ≠ 0) (hW : W.support.Finite) :
    transform K W k = ∑' x, piece K W k x := by
  have hs (v : Dir) : Summable fun x =>
      ((portion K W k v (x + vec v) - portion K W k v x : ℝ) : ℂ) * wave k x :=
    summable_of_hasFiniteSupport ((support_shift (portion_support hW k v) v).subset fun x hx h =>
      hx (by simp only at h ⊢; rw [h, Complex.ofReal_zero, zero_mul]))
  have hp (v : Dir) : Summable fun x => (portion K W k v x : ℂ) * wave k x :=
    summable_of_hasFiniteSupport ((portion_support (K := K) hW k v).subset fun x hx h =>
      hx (by simp only [h, Complex.ofReal_zero, zero_mul]))
  unfold piece
  rw [Summable.tsum_finsetSum fun v _ => (hs v).mul_left _]
  have hq (v : Dir) : ∑' x, conj (slope k v) *
      (((portion K W k v (x + vec v) - portion K W k v x : ℝ) : ℂ) * wave k x) =
        ∑' x, conj (slope k v) * slope k v * ((portion K W k v x : ℂ) * wave k x) := by
    rw [tsum_mul_left, tsum_shift (portion_support hW k v), ← mul_assoc, tsum_mul_left]
  rw [Finset.sum_congr rfl fun v _ => hq v,
    ← Summable.tsum_finsetSum fun v _ => (hp v).mul_left _, transform]
  refine tsum_congr fun x => ?_
  have h1 := congrArg (fun r : ℝ => (r : ℂ)) (sum_share hk h0 x)
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_one] at h1
  rw [← mul_one ((W x * K x : ℝ) : ℂ), ← h1, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [portion, Complex.ofReal_pow, ← Complex.conj_mul', Complex.ofReal_mul (W x * K x)]
  ring

/-- The constant in the bound after summation by parts. -/
def pieceConst : ℝ := 27 * (278528 + 2048 + 8 * stepConst)

theorem stepConst_pos : 0 < stepConst := by norm_num [stepConst]

theorem pieceConst_pos : 0 < pieceConst := by
  have := stepConst_pos
  unfold pieceConst
  positivity

theorem portion_step_le (h : IsTame K C) (hk : k ∈ zone) (h0 : k ≠ 0) (v : Dir) (x : Site) :
    ‖k‖^2 * |portion K W k v (x + vec v) - portion K W k v x| ≤
      C * (278528 + 2048 + 8 * stepConst) * (|W x| / weight x ^ 4 +
        |W (x + vec v) - W x| / weight x ^ 3) := by
  have hw := weight_pos x
  have hC := h.nonneg
  have hK' : |K (x + vec v)| ≤ 8 * C / weight x ^ 3 := by
    rw [le_div_iff₀ (pow_pos hw 3)]
    have h1 := pow_le_pow_left₀ hw.le (weight_le_step v x) 3
    have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (K (x + vec v)))
    linarith only [h2, h.decay (x + vec v)]
  have hp' := share_le_const hk h0 v (x + vec v)
  have hsp' := mul_nonneg (sq_nonneg ‖k‖) (share_nonneg k v (x + vec v))
  have hsp := mul_nonneg (sq_nonneg ‖k‖) (share_nonneg k v x)
  have t1 : |K (x + vec v)| * (‖k‖^2 * share k v (x + vec v)) ≤ 278528 * C / weight x ^ 3 := by
    refine (mul_le_mul hK' hp' hsp' (by positivity)).trans_eq ?_
    ring
  have t2 : |K (x + vec v) - K x| * (‖k‖^2 * share k v x) ≤ 2048 * C / weight x ^ 4 := by
    have hg : gain v x ≤ (1 + |(level v x : ℝ)|)^4 := by
      have ha := abs_nonneg (level v x : ℝ)
      have h4 : (level v x : ℝ)^4 = |(level v x : ℝ)|^4 := ((show Even 4 by decide).pow_abs _).symm
      rw [gain, h4]
      nlinarith only [pow_nonneg ha 3, pow_nonneg ha 2, ha]
    have h1 : |K (x + vec v) - K x| * gain v x ≤ C :=
      (mul_le_mul_of_nonneg_left hg (abs_nonneg _)).trans (h.step v x)
    refine (mul_le_mul_of_nonneg_left (share_le hk h0 v x) (abs_nonneg _)).trans ?_
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    linarith only [h1]
  have t3 : |K (x + vec v)| * (‖k‖^2 * |share k v (x + vec v) - share k v x|) ≤
      8 * stepConst * C / weight x ^ 4 := by
    refine (mul_le_mul hK' (share_step hk h0 v x) (by positivity) (by positivity)).trans_eq ?_
    rw [div_mul_div_comm]
    ring
  have he : portion K W k v (x + vec v) - portion K W k v x =
      (W (x + vec v) - W x) * (K (x + vec v) * share k v (x + vec v)) +
        W x * ((K (x + vec v) - K x) * share k v x) +
          W x * (K (x + vec v) * (share k v (x + vec v) - share k v x)) := by
    unfold portion
    ring
  have ha : ‖k‖^2 * |portion K W k v (x + vec v) - portion K W k v x| ≤
      |W (x + vec v) - W x| * (|K (x + vec v)| * (‖k‖^2 * share k v (x + vec v))) +
        |W x| * (|K (x + vec v) - K x| * (‖k‖^2 * share k v x)) +
          |W x| * (|K (x + vec v)| * (‖k‖^2 * |share k v (x + vec v) - share k v x|)) := by
    rw [he]
    refine (mul_le_mul_of_nonneg_left (abs_add_three _ _ _) (sq_nonneg _)).trans_eq ?_
    simp only [abs_mul, abs_of_nonneg (share_nonneg k v x), abs_of_nonneg (share_nonneg k v (x + vec v))]
    ring
  have u1 := mul_le_mul_of_nonneg_left t1 (abs_nonneg (W (x + vec v) - W x))
  have u2 := mul_le_mul_of_nonneg_left t2 (abs_nonneg (W x))
  have u3 := mul_le_mul_of_nonneg_left t3 (abs_nonneg (W x))
  have hs := stepConst_pos
  have z1 : 0 ≤ C * (|W (x + vec v) - W x| / weight x ^ 3) := by positivity
  have z2 : 0 ≤ C * (|W x| / weight x ^ 4) := by positivity
  have z3 := mul_nonneg hs.le z1
  refine ha.trans ?_
  calc
    _ ≤ 278528 * (C * (|W (x + vec v) - W x| / weight x ^ 3)) +
        (2048 + 8 * stepConst) * (C * (|W x| / weight x ^ 4)) := by
      refine (add_le_add (add_le_add u1 u2) u3).trans_eq ?_
      ring
    _ ≤ _ := by linarith only [z1, z2, z3]

theorem norm_piece_le (h : IsTame K C) (hk : k ∈ zone) (h0 : k ≠ 0) (x : Site) :
    ‖k‖ * ‖piece K W k x‖ ≤ C * pieceConst * (|W x| / weight x ^ 4 +
      (∑ v : Dir, |W (x + vec v) - W x|) / weight x ^ 3) := by
  let S := ∑ v : Dir, |W (x + vec v) - W x|
  have hk0 : 0 < ‖k‖ := norm_pos_iff.mpr h0
  have hw := weight_pos x
  have hC := h.nonneg
  have hs := stepConst_pos
  have hi (v : Dir) : ‖k‖ * ‖conj (slope k v) *
      (((portion K W k v (x + vec v) - portion K W k v x : ℝ) : ℂ) * wave k x)‖ ≤
        3 * (C * (278528 + 2048 + 8 * stepConst) * (|W x| / weight x ^ 4 + S / weight x ^ 3)) := by
    rw [norm_mul, norm_mul, norm_wave, mul_one, RCLike.norm_conj, Complex.norm_real,
      Real.norm_eq_abs]
    have h1 := mul_le_mul_of_nonneg_right (norm_slope_le k v)
      (abs_nonneg (portion K W k v (x + vec v) - portion K W k v x))
    have h2 := portion_step_le (W := W) h hk h0 v x
    have h3 : |W (x + vec v) - W x| ≤ S :=
      Finset.single_le_sum (f := fun v : Dir => |W (x + vec v) - W x|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ v)
    have h4 := mul_le_mul_of_nonneg_left (add_le_add_right (div_le_div_of_nonneg_right h3
      (pow_nonneg hw.le 3)) (|W x| / weight x ^ 4))
        (show 0 ≤ C * (278528 + 2048 + 8 * stepConst) by positivity)
    have h5 := mul_le_mul_of_nonneg_left h1 hk0.le
    linarith only [h2, h4, h5]
  rw [piece]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hk0.le).trans ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun v _ => hi v).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  rw [pieceConst]
  push_cast
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Twist
end
