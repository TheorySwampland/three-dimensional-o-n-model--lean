module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Score
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Individual trial gains and the residual phase

A countable list of trial vectors can be tested one vector at a time.
The comparison uses the linear real projection only. Neither the axis
subspace nor the full trial subspace needs to be standard here.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection

open UniqueCFT.Modular ClosedSubmodule Complex
open scoped InnerProductSpace

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (V : H →ₗᵢ[ℂ] E) (K : ClosedSubmodule ℝ H) (x : H)

/-- The normalized squared pairing with one trial. Null sources and
null trials both have gain zero. -/
def gain (y : E) : ℝ :=
  ⟪V (I • x) - V (proj K (I • x)), y⟫_ℝ ^ 2 / (‖x‖ ^ 2 * ‖y‖ ^ 2)

theorem gain_nonneg (y : E) : 0 ≤ gain V K x y :=
  div_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))

theorem gain_le_one (y : E) : gain V K x y ≤ 1 := by
  have h : ‖proj Kᗮ (I • x)‖ ≤ ‖x‖ :=
    (Submodule.norm_starProjection_apply_le _ _).trans_eq (by rw [norm_smul, norm_I, one_mul])
  rw [gain, ← map_sub, ← proj_perp]
  apply div_le_one_of_le₀ _ (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [← mul_pow, sq_le_sq, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [V.norm_map]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

theorem gain_zero_iff (y : E) : gain V K x y = 0 ↔
    ⟪V (I • x) - V (proj K (I • x)), y⟫_ℝ = 0 := by
  by_cases hx : x = 0
  · simp [hx, gain]
  by_cases hy : y = 0
  · simp [hy, gain]
  simp [gain, div_eq_zero_iff, hx, hy]

theorem weighted_zero_iff {ι : Type*} (Y : ι → E) {w : ι → ℝ}
    (hw : Summable w) (hp : ∀ i, 0 < w i) :
    (∑' i, w i * gain V K x (Y i)) = 0 ↔ ∀ i, gain V K x (Y i) = 0 := by
  have hn (i) := mul_nonneg (hp i).le (gain_nonneg V K x (Y i))
  have h := hw.of_nonneg_of_le hn fun i =>
    mul_le_of_le_one_right (hp i).le (gain_le_one V K x (Y i))
  constructor
  · intro he i
    have hz := le_antisymm ((h.le_tsum i fun j _ => hn j).trans_eq he) (hn i)
    exact (mul_eq_zero.mp hz).resolve_left (hp i).ne'
  · intro he
    simp [he]

variable {L : ClosedSubmodule ℝ E}

/-- Vanishing on the list extends to its closed real span. -/
theorem gain_zero_span {Y : Set E}
    (hd : (L : Set E) ⊆ closure (Submodule.span ℝ Y : Set E))
    (h : ∀ y ∈ Y, gain V K x y = 0) (y : E) (hy : y ∈ L) : gain V K x y = 0 := by
  let r := V (I • x) - V (proj K (I • x))
  rw [gain_zero_iff]
  have hc : IsClosed {z : E | ⟪r, z⟫_ℝ = 0} := isClosed_eq (by fun_prop) continuous_const
  refine closure_minimal ?_ hc (hd hy)
  intro z hz
  change z ∈ Submodule.span ℝ Y at hz
  change ⟪r, z⟫_ℝ = 0
  induction hz using Submodule.span_induction with
  | mem z hz => exact (gain_zero_iff V K x z).mp (h z hz)
  | zero => exact inner_zero_right _
  | add _ _ _ _ ha hb => rw [inner_add_right, ha, hb, zero_add]
  | smul _ _ _ ha => rw [real_inner_smul_right, ha, mul_zero]

/-- Rotating the real residual by minus i produces a vector in the
symplectic complement precisely when all the individual gains vanish. -/
theorem gain_phase_iff : (∀ y ∈ L, gain V K x y = 0) ↔
    V (x + I • proj K (I • x)) ∈ L.symplComp := by
  let z := V (x + I • proj K (I • x))
  have he : V (I • x) - V (proj K (I • x)) = I • z := by
    rw [← map_sub, show I • z = V (I • (x + I • proj K (I • x))) from
      (map_smul _ _ _).symm, smul_add, ← mul_smul, I_mul_I, neg_smul, one_smul,
      sub_eq_add_neg]
  rw [mem_symplComp_iff]
  refine forall_congr' fun y => forall_congr' fun _ => ?_
  rw [gain_zero_iff, he, real_inner_comm, inner_real_eq_re_inner,
    inner_smul_right, I_mul_re, neg_eq_zero]

variable [CompleteSpace E]

theorem gain_projection_iff (hu : ∀ z ∈ K, V z ∈ L) :
    (∀ y ∈ L, gain V K x y = 0) ↔ proj L (V (I • x)) = V (proj K (I • x)) := by
  constructor
  · intro h
    exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero (hu _ (proj_mem _ _))
      (fun y hy => (gain_zero_iff V K x y).mp (h y hy))
  · intro he y hy
    rw [gain_zero_iff, ← he]
    exact Submodule.starProjection_inner_eq_zero _ _ (show y ∈ L.toSubmodule from hy)

/-- The weighted measurement on a total list recovers the exact projection
test, including the case of an identically zero source. -/
theorem weighted_projection_iff {ι : Type*} (Y : ι → E) {w : ι → ℝ}
    (hw : Summable w) (hp : ∀ i, 0 < w i)
    (hd : closure (Submodule.span ℝ (Set.range Y) : Set E) = (L : Set E))
    (hu : ∀ z ∈ K, V z ∈ L) :
    (∑' i, w i * gain V K x (Y i)) = 0 ↔ proj L (V (I • x)) = V (proj K (I • x)) := by
  rw [weighted_zero_iff V K x Y hw hp, ← gain_projection_iff V K x hu]
  constructor
  · intro h
    exact gain_zero_span V K x hd.ge (Set.forall_mem_range.mpr h)
  · intro h i
    exact h _ (show Y i ∈ (L : Set E) from hd ▸
      subset_closure (Submodule.subset_span (Set.mem_range_self i)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection
end
