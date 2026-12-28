module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Pole.Reach
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Pole.Monotone
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Series

/-! At each step, first split through the separating shell and then
cover it twice by the same collection of radius-s boxes. Only the
direction of the far leg depends on the chosen patch. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Wire.Pole

open NonGaussian.Bridge Thermal.Ring
open Ring.Patch (τ)

variable {s N k : ℕ} {β z : ℝ} {c : Site} {x : ↥(box N)}

private theorem cover_bound (hs : 1 ≤ s) {E : Type} [Fintype E]
    (g : NonGaussian.Bridge.Graph ↥(box N) E) (A : Finset ↥(box N)) (c : Site)
    (hd : ∀ j, Disjoint A (block s N (advance s c j)))
    (hu : ∀ j, τ g A (block s N (advance s c j)) ≤ z) :
    τ g A (wall s N c) ≤ patches 40 * z := by
  refine (Patch.split_one g A _ (patch s N c) (patch_subset _ _ _)
    (fun _ hx => cover hs hx)).trans ?_
  refine (Finset.sum_le_sum fun j _ =>
    (enlarge g (Finset.Subset.refl A) Finset.inter_subset_right (hd j)).trans (hu j)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Face.card]

theorem through (hs : 1 ≤ s) (hβ : 0 ≤ β) (h : Reach s N (k+1) c x.val)
    {u v : ℝ}
    (hn : ∀ j, τ (freeGraph hβ (box N)) (block s N c) (block s N (advance s c j)) ≤ u)
    (hf : ∀ j, τ (freeGraph hβ (box N)) (block s N (advance s c j)) {x} ≤ v) :
    τ (freeGraph hβ (box N)) (block s N c) {x} ≤ patches 40 ^ 2 * u * v := by
  let g := freeGraph hβ (box N)
  have hd : Disjoint (inside s N c) (wall s N c) := Finset.disjoint_sdiff
  refine (Series.split g _ _ _ _ (block_inside hs) hd h.target (barrier hs hβ c)).trans ?_
  have h₁ : τ g (block s N c) (wall s N c) ≤ patches 40 * u := by
    refine cover_bound hs g _ _ ?_ hn
    intro j
    refine Finset.disjoint_left.mpr fun _ hx hy => Finset.disjoint_left.mp
      (cubes_disjoint hs (next_normal s c j)) (mem_block.mp hx) (mem_block.mp hy)
  have h₂ : τ g (wall s N c) {x} ≤ patches 40 * v := by
    rw [swap g (h.target.mono_right Finset.subset_union_right).symm]
    refine cover_bound hs g _ _ (fun j => (h.step j).apart.symm) fun j => ?_
    rw [swap g (h.step j).apart.symm]
    exact hf j
  exact (mul_le_mul h₁ h₂ (Patch.nonneg ..) ((Patch.nonneg ..).trans h₁)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Wire.Pole
