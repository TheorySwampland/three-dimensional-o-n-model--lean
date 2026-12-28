module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Axis
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Tactic.Ring

/-! Absolute convergence in a real chart turns the arc test into
integral bounds without dividing by a possibly vanishing monomial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue

open Finsupp Set

variable {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : ι → (ι →₀ ℕ) → E} {q : ℕ} {r : ℝ} {α β : ι →₀ ℕ}

private theorem ArcOrder.support (h : ArcOrder α q C) (hq : q ≤ 1) {i : ι}
    (hc : C i β ≠ 0) : α ≤ β ∧ α.degree + q ≤ β.degree := by
  have he : α ≤ β := by_contra fun hn => hc (h.zero_of_not_le i hn)
  refine ⟨he, ?_⟩
  rcases he.eq_or_lt with rfl | hlt
  · rcases Nat.eq_zero_or_pos q with rfl | hpos
    · exact le_rfl
    have hq' : q = 1 := by omega
    subst q
    exact (hc (h.zero_at_leading i)).elim
  exact (Nat.add_le_add_left hq _).trans (degree_strictMono hlt)

/-- The norm majorant summed over all columns of a chart. -/
def mass (C : ι → (ι →₀ ℕ) → E) (r : ℝ) : ℝ :=
  ∑ i, ∑' β : ι →₀ ℕ, ‖C i β‖ * r ^ β.degree

def factor (C : ι → (ι →₀ ℕ) → E) (r : ℝ) (α : ι →₀ ℕ) (q : ℕ) : ℝ :=
  mass C r / r ^ (α.degree + q)

omit [NormedSpace ℝ E] in
theorem factor_nonneg (C : ι → (ι →₀ ℕ) → E) (hr : 0 ≤ r) (α : ι →₀ ℕ) (q : ℕ) :
    0 ≤ factor C r α q :=
  div_nonneg (Finset.sum_nonneg fun _ _ =>
    tsum_nonneg fun _ => mul_nonneg (norm_nonneg _) (pow_nonneg hr _)) (pow_nonneg hr _)

variable [DecidableEq ι] {i : ι} {t : ℝ} {y : ι → ℝ}
    {Ω : (ι → ℝ) → (ι → ℝ) →L[ℝ] E}

/-- The usual convergent expansion of the columns multiplied by their
own coordinate. The coefficients do not depend on the endpoint y. -/
structure Convergent (Ω : (ι → ℝ) → (ι → ℝ) →L[ℝ] E)
    (C : ι → (ι →₀ ℕ) → E) (r : ℝ) : Prop where
  radius : 0 < r
  summable : ∀ i, Summable fun β : ι →₀ ℕ => ‖C i β‖ * r ^ β.degree
  expansion : ∀ i y, ‖y‖ ≤ r →
    HasSum (fun β => mono β y • C i β) (Ω y (direction y i))

theorem Convergent.column (hs : Convergent Ω C r) (h : ArcOrder α q C)
    (hq : q ≤ 1) (hy : ‖y‖ ≤ r) (i : ι) :
    ‖Ω y (direction y i)‖ ≤ factor C r α q * ‖y‖ ^ q * |mono α y| := by
  have hr := hs.radius
  let p := α.degree + q
  have hM : (∑' β : ι →₀ ℕ, ‖C i β‖ * r ^ β.degree) ≤ mass C r :=
    Finset.single_le_sum (f := fun j => ∑' β : ι →₀ ℕ, ‖C j β‖ * r ^ β.degree)
      (fun _ _ => tsum_nonneg fun _ => mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _))
      (Finset.mem_univ i)
  have hbound (β : ι →₀ ℕ) :
      ‖r ^ p • mono β y • C i β‖ ≤ (|mono α y| * ‖y‖ ^ q) * (‖C i β‖ * r ^ β.degree) := by
    by_cases hc : C i β = 0
    · simp [hc]
    obtain ⟨hle, hd⟩ := h.support hq hc
    have he := mul_le_mul_of_nonneg_right (mono_bound hy hle hd) (norm_nonneg (C i β))
    rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hr _), Real.norm_eq_abs]
    unfold p
    exact (show _ = |mono β y| * r ^ (α.degree + q) * ‖C i β‖ by ring).trans_le
      (he.trans_eq (by ring))
  have ht := ((hs.expansion i y hy).const_smul (r ^ p)).norm_le_of_bounded
    ((hs.summable i).hasSum.mul_left (|mono α y| * ‖y‖ ^ q)) hbound
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hr _)] at ht
  apply le_of_mul_le_mul_left _ (pow_pos hr p)
  apply ht.trans
  apply (mul_le_mul_of_nonneg_left hM (mul_nonneg (abs_nonneg _)
    (pow_nonneg (norm_nonneg _) _))).trans_eq
  change _ = r ^ p * (mass C r / r ^ p * ‖y‖ ^ q * |mono α y|)
  rw [← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ (pow_pos hr p).ne']
  ring

theorem Convergent.tangent (hs : Convergent Ω C r) (h : ArcOrder α q C)
    (hq : q ≤ 1) (hy : ‖y‖ ≤ r) (hi : 0 < α i) (ht : t ∈ Ioc (0 : ℝ) 1) :
    ‖Ω (axis y i t) (direction y i)‖ ≤ factor C r α q * ‖y‖ ^ q * |mono α y| := by
  have ht' : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
  have hn := axis_norm y i ht'
  have he := hs.column h hq (hn.trans hy) i
  rw [axis_direction, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1] at he
  apply le_of_mul_le_mul_left _ ht.1
  apply he.trans
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn _)
    (factor_nonneg C hs.radius.le α q)) (mono_axis_le hi y ht') (abs_nonneg _)
    (mul_nonneg (factor_nonneg C hs.radius.le α q) (pow_nonneg (norm_nonneg _) _))).trans_eq
      (by ring)

/-- The coordinate may already vanish. This estimate never cancels it. -/
theorem Convergent.integral (hs : Convergent Ω C r) (h : ArcOrder α q C)
    (hq : q ≤ 1) (hy : ‖y‖ ≤ r) (hi : 0 < α i) :
    (∫ t in (0 : ℝ)..1, ‖Ω (axis y i t) (direction y i)‖) ≤
      factor C r α q * ‖y‖ ^ q * |mono α y| := by
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs]
  have he := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 1) (C := factor C r α q * ‖y‖ ^ q * |mono α y|)
    (f := fun t => ‖Ω (axis y i t) (direction y i)‖) (by
      rw [uIoc_of_le zero_le_one]
      intro t ht
      rw [norm_norm]
      exact hs.tangent h hq hy hi ht)
  simpa only [sub_zero, abs_one, mul_one] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue
end
