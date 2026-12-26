module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Capacity.Signal
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Capacity.Stick

/-! Averaging the cost over the cells in a tube converts the hit estimate
to a sum over the same cells as the reflected Newton square. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Capacity

open Finset MeasureTheory Filter
open Fat
open Mass (Space)
open Mark
open scoped Classical ENNReal Topology

variable {m g g₀ a : ℕ} {P U : Finset Cell} {α κ : ℝ}

/-- Number of fine cells per tube. -/
def count (g a : ℕ) : ℝ := extent g a 0 * (extent g a 1 : ℝ) * extent g a 2

theorem count_eq (g a : ℕ) (x : Cell) : count g a = (tube g a x).card := by
  rw [card_tube, count]
  push_cast
  rfl

theorem count_pos (g a : ℕ) : 0 < count g a := by
  rw [count_eq g a 0]
  exact Nat.cast_pos.mpr (card_pos.mpr ⟨_, self_mem_tube⟩)

theorem volume_tube (ha : 2 * a ≤ g) :
    count g a * side g ^ 3 = width a ^ 2 * length a := by
  have h0 : (extent g a 0 : ℝ) * side g = width a := (mul_comm _ _).trans (extent_side ha 0)
  have h1 : (extent g a 1 : ℝ) * side g = width a := (mul_comm _ _).trans (extent_side ha 1)
  have h2 : (extent g a 2 : ℝ) * side g = length a := (mul_comm _ _).trans (extent_side ha 2)
  rw [count, sq]
  exact (show _ = _ from by ring).trans (congrArg₂ (· * ·) (congrArg₂ (· * ·) h0 h1) h2)

theorem sum_tube (hp : ∀ x ∈ P, tube g a x ⊆ P) (F : Cell → ℝ) :
    ∑ x ∈ P, ∑ z ∈ tube g a x, F z = count g a * ∑ x ∈ P, F x := by
  have h1 (x) (hx : x ∈ P) : tube g a x = P.filter fun z => x ∈ tube g a z := by
    ext z
    rw [mem_filter]
    exact ⟨fun h => ⟨hp x hx h, by rw [tube_eq h]; exact self_mem_tube⟩,
      fun h => by rw [tube_eq h.2]; exact self_mem_tube⟩
  have h2 (x) (hx : x ∈ P) : ∑ z ∈ tube g a x, F z = ∑ z ∈ P, if x ∈ tube g a z then F z else 0 := by
    rw [h1 x hx, sum_filter]
  rw [sum_congr rfl h2, sum_comm, mul_sum]
  refine sum_congr rfl fun z hz => ?_
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (hp z hz), sum_const, nsmul_eq_mul, count_eq _ _ z]

theorem cover (U : Finset Cell) (ha : g₀ ≤ a) (g : ℕ) : ∀ x ∈ refine_cells g₀ g U,
    tube g a x ⊆ refine_cells g₀ g U := by
  intro x hx z hz
  obtain ⟨p, hp, h1⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨p, hp, tube_subset_parts ha h1 hz⟩

variable (B : Board m)

theorem signal_mono (hα : 0 < α) (hκ : 0 < κ) (g a : ℕ) {P' : Finset Cell} (h : P ⊆ P') :
    signal B α κ g a P ≤ signal B α κ g a P' := by
  have hp (x : Cell) (y : Site) := costAt_nonneg B hα hκ g a x y
  refine (sum_le_sum fun x' _ => sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg h fun x _ _ => hp x y) (B.nonneg (mirror x') y)).trans ?_
  exact sum_le_sum_of_subset_of_nonneg h fun _ _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (B.nonneg _ _) (sum_nonneg fun _ _ => hp _ _)

/-- The double count over all pairs of root cells. -/
theorem signal_le (hα : 0 < α) (hκ : 0 < κ) (hp : ∀ x ∈ P, tube g a x ⊆ P)
    (F : Cell → Cell → ℝ) (hF : ∀ x ∈ P, ∀ x' ∈ P, ∀ y ∈ B.sites,
      B.cost (mirror x') y * (B.kernel y).real (meets m (sites B g a x)) ≤
        factor α a * (count g a * F x x') * B.cost (mirror x') y)
    (hf : 0 < factor α a) :
    signal B α κ g a P ≤ ∑ x ∈ P, ∑ x' ∈ P, F x x' * ∑ y ∈ B.sites, B.cost (mirror x') y := by
  have h1 := count_pos g a
  rw [sum_comm (s := P) (f := fun x x' => F x x' * ∑ y ∈ B.sites, B.cost (mirror x') y)]
  refine sum_le_sum fun x' hx' => ?_
  simp only [mul_sum]
  rw [sum_comm (s := P)]
  refine sum_le_sum fun y hy => le_of_mul_le_mul_left ?_ (mul_pos hf h1)
  rw [mul_assoc, ← sum_tube hp]
  simp only [mul_sum]
  refine sum_le_sum fun x hx => ?_
  have h2 := mul_le_mul_of_nonneg_left (tube_cost_le B hα hκ g a x y) (B.nonneg (mirror x') y)
  simp only [mul_sum] at h2
  refine le_trans ?_ ((h2.trans (hF x hx x' hx' y hy)).trans_eq (by ring))
  exact sum_le_sum fun _ _ => le_of_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Capacity
end
