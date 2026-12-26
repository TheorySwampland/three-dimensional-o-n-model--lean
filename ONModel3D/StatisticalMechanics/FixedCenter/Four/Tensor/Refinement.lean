module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Tensor.Gram

/-! Splitting a column into m copies at inverse square root scale
preserves both the block covariance and the scalar majorant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Tensor

open Finset Function Large.Wick
open Stiffness.Predict (dot read lifted lift avg rms state Bessel Fits coordinate)
open scoped ComplexConjugate

variable {τ κ Ω : Type*} [Fintype κ]

def Column.shrink (y : Column τ κ) (m : ℕ) : Column τ κ where
  radius a := y.radius a / √m
  map a := Matrix.of fun k j => y.map a k j / √m
  nonneg a := div_nonneg (y.nonneg a) (Real.sqrt_nonneg _)
  bound a f := by
    simp only [Matrix.of_apply, div_mul_eq_mul_div, ← sum_div, div_pow]
    exact div_le_div_of_nonneg_right (y.bound a f) (sq_nonneg _)

def subdivide (m : ℕ) : List (Column τ κ) → List (Column τ κ)
  | [] => []
  | y :: L => List.replicate m (y.shrink m) ++ subdivide m L

theorem radii_subdivide (m : ℕ) (L : List (Column τ κ)) :
    (subdivide m L).map Column.radius = Large.Wick.refine m (L.map Column.radius) := by
  induction L with
  | nil => rfl
  | cons y L ih =>
    rw [subdivide, List.map_append, ih, List.map_cons, Large.Wick.refine, List.map_replicate]
    rfl

theorem length_subdivide (m : ℕ) (L : List (Column τ κ)) :
    (subdivide m L).length = L.length * m := by
  simpa only [List.length_map, length_refine] using congrArg List.length (radii_subdivide m L)

theorem mem_subdivide {m : ℕ} {L : List (Column τ κ)} {z : Column τ κ}
    (hz : z ∈ subdivide m L) : ∃ y ∈ L, z.radius = fun a => y.radius a / √m := by
  have h := List.mem_map_of_mem (f := Column.radius) hz
  rw [radii_subdivide] at h
  obtain ⟨w, hw, he⟩ := mem_refine h
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hw
  exact ⟨y, hy, he⟩

theorem price_subdivide {m : ℕ} (hm : 0 < m) (L : List (Column τ κ)) :
    price (subdivide m L) = price L := by
  rw [price, radii_subdivide]
  exact funext fun a => funext fun b => blend_refine hm _ a b

theorem kernel_subdivide {m : ℕ} (hm : 0 < m) (L : List (Column τ κ)) :
    kernel (subdivide m L) = kernel L := by
  funext s t
  induction L with
  | nil => rfl
  | cons y L ih =>
    have hp : (m:ℝ) ≠ 0 := by positivity
    unfold kernel at ih ⊢
    rw [subdivide, List.map_append, List.map_replicate, List.sum_append, List.sum_replicate, ih,
      List.map_cons, List.sum_cons, nsmul_eq_mul]
    congr 1
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    simp only [Column.shrink, Matrix.of_apply, div_mul_div_comm,
      Real.mul_self_sqrt (Nat.cast_nonneg m)]
    exact mul_div_cancel₀ _ hp

theorem cross_subdivide {m : ℕ} (hm : 0 < m) (L : List (Column τ κ))
    (ζ : Ω → τ → κ → ℝ) : cross ζ (subdivide m L) = cross ζ L := by
  funext σ a b
  simp only [cross, kernel_subdivide hm]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Tensor
end
