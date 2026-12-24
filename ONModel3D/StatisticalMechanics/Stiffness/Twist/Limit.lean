module

public import ONModel3D.StatisticalMechanics.Stiffness.Twist.Summation
public import ONModel3D.StatisticalMechanics.Stiffness.Twist.Cutoff
import Mathlib.Analysis.Normed.Group.Tannery

/-! The transform of a kernel of critical decay as the limit of its averaged
transforms at a nonzero momentum. The distance to the sum over a ball of
radius `R` is at most the inverse of `R` times the momentum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Twist

open Filter
open scoped Topology ComplexConjugate

variable {K W : Site → ℝ} {C : ℝ} {k l : Momentum}

/-- The conditionally convergent transform. -/
def limit (K : Site → ℝ) (k : Momentum) : ℂ := ∑' x, piece K (fun _ => 1) k x

theorem summable_piece (h : IsTame K C) (hk : k ∈ zone) (h0 : k ≠ 0) :
    Summable (piece K (fun _ => 1) k) := by
  have hn : 0 < ‖k‖ := norm_pos_iff.mpr h0
  refine Summable.of_norm_bounded (summable_inv_four.mul_left (C * pieceConst / ‖k‖)) fun x => ?_
  have h1 := norm_piece_le (W := fun _ => 1) h hk h0 x
  simp only [sub_self, abs_zero, Finset.sum_const_zero, zero_div, add_zero, abs_one] at h1
  rw [div_mul_eq_mul_div, le_div_iff₀ hn, mul_comm]
  simpa only [one_div] using h1

theorem tendsto_fejer_transform (h : IsTame K C) (hk : k ∈ zone) (h0 : k ≠ 0) :
    Tendsto (fun n => transform K (fejer n) k) atTop (𝓝 (limit K k)) := by
  have hn : 0 < ‖k‖ := norm_pos_iff.mpr h0
  simp only [transform_eq hk h0 (fejer_support _)]
  refine tendsto_tsum_of_dominated_convergence
    (bound := fun x => C * pieceConst * 82 / ‖k‖ * (weight x ^ 4)⁻¹)
    (summable_inv_four.mul_left _) (fun x => ?_) (Eventually.of_forall fun n x => ?_)
  · unfold piece portion
    refine tendsto_finsetSum _ fun v _ => Tendsto.const_mul _ (Tendsto.mul_const _ ?_)
    refine (Complex.continuous_ofReal.tendsto _).comp ?_
    exact (((tendsto_fejer _).mul_const _).mul_const _).sub
      (((tendsto_fejer _).mul_const _).mul_const _)
  · have hw := weight_pos x
    have h1 := norm_piece_le (W := fejer n) h hk h0 x
    have h2 : |fejer n x| ≤ 1 := by
      rw [abs_of_nonneg (fejer_nonneg n x)]
      exact fejer_le_one n x
    have h3 : ∑ v : Dir, |fejer n (x + vec v) - fejer n x| ≤ 81 / weight x := by
      refine (Finset.sum_le_sum fun v _ => fejer_step n v x).trans_eq ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast
      ring
    have h4 := div_le_div_of_nonneg_right h2 (pow_nonneg hw.le 4)
    have h5 := div_le_div_of_nonneg_right h3 (pow_nonneg hw.le 3)
    rw [div_div, ← pow_succ'] at h5
    have h6 := h1.trans (mul_le_mul_of_nonneg_left (add_le_add h4 h5)
      (mul_nonneg h.nonneg pieceConst_pos.le))
    rw [div_mul_eq_mul_div, le_div_iff₀ hn, mul_comm]
    refine h6.trans_eq ?_
    ring

/-- The transform over a ball approximates the limit at the scale of the inverse momentum. -/
theorem limit_error (h : IsTame K C) (hk : k ∈ zone) (h0 : k ≠ 0) {R : ℕ} (hR : 2 ≤ R) :
    ‖limit K k - transform K (flat R) k‖ * (‖k‖ * R) ≤ 1924 * (C * pieceConst) := by
  have hn : 0 < ‖k‖ := norm_pos_iff.mpr h0
  have hf : (flat R).support.Finite := (cube (2*R)).finite_toSet.subset fun x hx =>
    Finset.mem_coe.mpr (by_contra fun h => hx (flat_support (by omega) h))
  have hs : Summable (piece K (flat R) k) := by
    refine summable_of_hasFiniteSupport ?_
    have h1 : (⋃ v : Dir, (fun x => flat R (x + vec v)).support ∪ (flat R).support).Finite :=
      Set.finite_iUnion fun v => (hf.preimage (add_left_injective (vec v)).injOn).union hf
    refine h1.subset fun x hx => ?_
    by_contra hc
    simp only [Set.mem_iUnion, Set.mem_union, Function.mem_support, not_exists, not_or, not_not] at hc
    exact hx (Finset.sum_eq_zero fun v _ => by simp [portion, (hc v).1, (hc v).2])
  have he : limit K k - transform K (flat R) k = ∑' x, piece K (fun y => 1 - flat R y) k x := by
    rw [limit, transform_eq hk h0 hf, ← (summable_piece h hk h0).tsum_sub hs]
    refine tsum_congr fun x => ?_
    unfold piece portion
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    push_cast
    ring
  have hC : 0 ≤ C * pieceConst := mul_nonneg h.nonneg pieceConst_pos.le
  obtain ⟨h1,h2⟩ := tail_le (R := R-1) (by omega)
  let b (x : Site) : ℝ := if ((R-1 : ℕ) : ℝ) ≤ ‖x‖ then (weight x ^ 4)⁻¹ else 0
  have hb (x : Site) : ‖piece K (fun y => 1 - flat R y) k x‖ ≤ C * pieceConst * 37 / ‖k‖ * b x := by
    have h3 := (norm_piece_le (W := fun y => 1 - flat R y) h hk h0 x).trans
      (mul_le_mul_of_nonneg_left (flat_error hR x) hC)
    rw [div_mul_eq_mul_div, le_div_iff₀ hn, mul_comm]
    refine h3.trans_eq ?_
    ring
  have h4 := tsum_of_norm_bounded (h1.mul_left (C * pieceConst * 37 / ‖k‖)).hasSum hb
  rw [tsum_mul_left] at h4
  have h5 := h4.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hr : (R:ℝ) ≤ 2 * ((R-1 : ℕ) : ℝ) := by exact_mod_cast (by omega : R ≤ 2 * (R-1))
  have hr' : (0:ℝ) < ((R-1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < R-1)
  rw [he]
  have h6 : C * pieceConst * 37 / ‖k‖ * (26 / ((R-1 : ℕ) : ℝ)) * (‖k‖ * R) =
      962 * (C * pieceConst) * (R / ((R-1 : ℕ) : ℝ)) := by
    field_simp
    ring
  have h7 := mul_le_mul_of_nonneg_right h5 (show 0 ≤ ‖k‖ * (R:ℝ) by positivity)
  rw [h6] at h7
  have h8 := mul_le_mul_of_nonneg_left ((div_le_iff₀ hr').mpr hr) (show 0 ≤ 962 * (C * pieceConst) by positivity)
  linarith only [h7, h8]

theorem transform_flat (R : ℕ) (hR : 0 < R) (k : Momentum) :
    transform K (flat R) k = ∑ x ∈ cube (2*R), ((flat R x * K x : ℝ) : ℂ) * wave k x :=
  tsum_eq_sum fun x hx => by rw [flat_support hR hx, zero_mul, Complex.ofReal_zero, zero_mul]

theorem continuous_transform_flat (K : Site → ℝ) {R : ℕ} (hR : 0 < R) :
    Continuous (transform K (flat R)) := by
  simp only [funext (transform_flat (K := K) R hR)]
  exact continuous_finsetSum _ fun x _ => continuous_const.mul (continuous_wave x)

/-- The transform over a ball varies at most by its radius times the change of momentum. -/
theorem transform_flat_sub (h : IsTame K C) {R : ℕ} (hR : 0 < R) (k l : Momentum) :
    ‖transform K (flat R) k - transform K (flat R) l‖ ≤ 234 * C * (R * ‖k - l‖) := by
  have hC := h.nonneg
  rw [transform_flat R hR, transform_flat R hR, ← Finset.sum_sub_distrib]
  have hi (x : Site) : ‖((flat R x * K x : ℝ) : ℂ) * wave k x - ((flat R x * K x : ℝ) : ℂ) * wave l x‖ ≤
      3 * C * ‖k - l‖ * (weight x ^ 2)⁻¹ := by
    have hw := weight_pos x
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (flat_nonneg R x), ← div_eq_mul_inv, le_div_iff₀ (pow_pos hw 2)]
    have h1 := mul_le_mul_of_nonneg_right (flat_le_one R x) (abs_nonneg (K x))
    have h2 := mul_le_mul h1 (norm_wave_sub_le k l x) (norm_nonneg _) (by positivity)
    have h3 : ‖x‖ ≤ weight x := le_add_of_nonneg_left zero_le_one
    have h4 := mul_le_mul_of_nonneg_left h3
      (show 0 ≤ |K x| * ‖k - l‖ * weight x ^ 2 by positivity)
    have h5 := mul_le_mul_of_nonneg_right (h.decay x) (norm_nonneg (k - l))
    have h6 := mul_le_mul_of_nonneg_right h2 (pow_nonneg hw.le 2)
    linarith only [h4, h5, h6]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun x _ => hi x).trans ?_)
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_inv_sq_le (2*R)) (by positivity)).trans ?_
  have hr : (1:ℝ) ≤ R := by exact_mod_cast hR
  have h1 := mul_le_mul_of_nonneg_left hr (show 0 ≤ C * ‖k - l‖ by positivity)
  push_cast
  linarith only [h1]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Twist
end
