module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Definition

/-!
# Sums over lattice words as integrals over cells

A function of several lattice sites is constant on products of the
half-open cubic cells. Its integral is the sum of its values times one
cell volume for each site.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Contact

open Critical.Interaction MeasureTheory QFTInfra.Foundation
open Critical (Spacing)
open Stress (position)
open Scaling (Collision.cell)

variable {m : ℕ} {a : Spacing}

/-- The product cell of a word of sites. -/
def block (a : Spacing) (p : Fin m → Site) : Set (Config 2 m) :=
  Set.pi Set.univ fun i => Critical.cell a (p i)

theorem mem_block {p : Fin m → Site} {X : Config 2 m} :
    X ∈ block a p ↔ Collision.cell a ∘ X = p := by
  rw [block, Set.mem_univ_pi, funext_iff]
  rfl

theorem measurable_block (p : Fin m → Site) : MeasurableSet (block a p) :=
  MeasurableSet.univ_pi fun i =>
    Critical.measurable_translationSite a (measurableSet_singleton (p i))

theorem volume_block (p : Fin m → Site) :
    (volume : Measure (Config 2 m)).real (block a p) = (a.val ^ 3) ^ m := by
  rw [Measure.real_def, block, volume_pi_pi, ENNReal.toReal_prod]
  simp only [Critical.volume_cell, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem measurable_cells (a : Spacing) :
    Measurable fun X : Config 2 m => Collision.cell a ∘ X :=
  Measurable.of_eval fun i =>
    (Scaling.Collision.measurable_cell a).comp (measurable_pi_apply i)

/-- The integral of a step function is a finite sum over lattice words. -/
theorem integral_cells (a : Spacing) (u : (Fin m → Site) → ℝ) {s : Finset (Fin m → Site)}
    (hs : ∀ p ∉ s, u p = 0) :
    ∫ X : Config 2 m, u (Collision.cell a ∘ X) = (a.val ^ 3) ^ m * ∑ p ∈ s, u p := by
  have hpos : (0 : ℝ) < (a.val ^ 3) ^ m := pow_pos (pow_pos a.property 3) m
  have he (X : Config 2 m) : u (Collision.cell a ∘ X) =
      ∑ p ∈ s, (block a p).indicator (fun _ => u p) X := by
    classical
    simp only [Set.indicator_apply, mem_block]
    rw [Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · exact hs _ h
  simp only [he]
  rw [integral_finsetSum, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [integral_indicator_const _ (measurable_block p), volume_block, smul_eq_mul]
  · intro p _
    refine (integrable_indicator_iff (measurable_block p)).mpr
      (integrableOn_const fun h => ?_)
    have hv := volume_block (a := a) p
    rw [Measure.real_def, h, ENNReal.toReal_top] at hv
    exact hpos.ne hv

/-- The lower corner of a cell is within one spacing of each of its points. -/
theorem position_cell (a : Spacing) (x : Point 2) :
    ‖position a (Collision.cell a x) - x‖ ≤ a.val := by
  rw [← dist_eq_norm]
  exact Scaling.Collision.rounded_dist a x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Contact
end
