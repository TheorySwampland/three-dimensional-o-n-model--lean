module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Cell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Bounded overlap of the enlarged terminal cells of height/stop.md.
The constants do not depend on the number of descendants of an ancestor.
The same tile indices and half-open boundary convention are used in the
height tests and in the count. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.History

open Height
open scoped ENNReal

variable {n m A : ℕ} {x c p : Site}

/-- The index of any cell covering x differs by at most A+1 from
the index of the cell containing x. -/
theorem index_offset (h : Inside (midpoint n c) (A * (2 : ℝ) ^ n) (point x)) :
    c - tile n x ∈ box (A + 1) := by
  refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_
  have hb := ((inside_cell n x).trans h.symm) i
  change |((c i : ℝ) + 1 / 2) * 2 ^ n - ((tile n x i : ℝ) + 1 / 2) * 2 ^ n| ≤ _ at hb
  have hp : 0 < (2 : ℝ) ^ n := by positivity
  have ht : -((A : ℝ) + 1) ≤ (c i : ℝ) - tile n x i ∧
      (c i : ℝ) - tile n x i ≤ (A : ℝ) + 1 := by
    obtain ⟨hl, hu⟩ := abs_le.mp hb
    constructor <;> apply le_of_mul_le_mul_right _ hp <;> linarith only [hl, hu, hp]
  simp only [Pi.sub_apply]
  exact_mod_cast ht

/-- Passing to an ancestor enlarges the admissible radius by only
one ancestor side length. -/
theorem inside_ancestor (hnm : n ≤ m) (h : ∃ b, tile n b = c ∧ tile m b = p)
    (hx : Inside (midpoint n c) (A * (2 : ℝ) ^ n) (point x)) :
    Inside (midpoint m p) ((A + 1 : ℝ) * 2 ^ m) (point x) := by
  obtain ⟨b, rfl, rfl⟩ := h
  refine (((inside_cell m b).trans (inside_cell n b).symm).trans hx).mono ?_
  have hs := dyadic_le hnm
  have ha := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) A)
  linarith only [ha, hs]

variable {I : Type*} [DecidableEq I] {loc : I → Site}
  {S : Finset Site} {U : Site → Finset I} {D : Finset I}

/-- Uniform multiplicity at a fixed true endpoint, including endpoints
outside the original parent. -/
theorem cover_count
    (hU : ∀ c ∈ S, ∀ b ∈ U c, Inside (midpoint n c) (A * (2 : ℝ) ^ n) (point (loc b)))
    (b : I) : (S.filter fun c => b ∈ U c).card ≤ (box (A + 1)).card := by
  refine Finset.card_le_card_of_injOn (fun c => c - tile n (loc b)) ?_ ?_
  · intro c hc
    obtain ⟨hs, hb⟩ := Finset.mem_filter.mp hc
    exact index_offset (hU c hs b hb)
  · intro c _ c' _ he
    exact sub_left_inj.mp he

/-- Count the enlarged windows against the actual nonnegative response.
In particular this estimate remains homogeneous when the response tends
to zero. -/
theorem cover_sum (hnm : n ≤ m)
    (hp : ∀ c ∈ S, ∃ b, tile n b = c ∧ tile m b = p)
    (hU : ∀ c ∈ S, ∀ b ∈ U c, Inside (midpoint n c) (A * (2 : ℝ) ^ n) (point (loc b)))
    (hD : ∀ b, Inside (midpoint m p) ((A + 1 : ℝ) * 2 ^ m) (point (loc b)) → b ∈ D)
    (H : I → ℝ≥0∞) :
    (∑ c ∈ S, ∑ b ∈ U c, H b) ≤ ((box (A + 1)).card : ℝ≥0∞) * ∑ b ∈ D, H b := by
  have he (c) (hc : c ∈ S) : U c = D.filter fun b => b ∈ U c := by
    ext b
    rw [Finset.mem_filter]
    exact ⟨fun hb => ⟨hD b (inside_ancestor hnm (hp c hc) (hU c hc b hb)), hb⟩, And.right⟩
  have hs (c) (hc : c ∈ S) : (∑ b ∈ U c, H b) =
      ∑ b ∈ D, if b ∈ U c then H b else 0 := by
    rw [← Finset.sum_filter, ← he c hc]
  rw [Finset.sum_congr rfl hs, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_left (Nat.cast_le.mpr (cover_count hU b)) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.History
end
