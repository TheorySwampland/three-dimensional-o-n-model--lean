module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Thin
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Functional

/-! One fixed order of the marks of a prefix is at most the product of its clocks before the last mark. This is the form in which readings after a prefix are estimated. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order

open MeasureTheory
open Bridge Bridge.Chain Bridge.Chain.Marks
open scoped ENNReal
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] (g : Bridge.Graph I E)
  {α w : I → ℝ≥0∞} {q : I → ℝ} {Φ : I → Reading I}

/-- One order of the marks before the last one is at most the product of their clocks. -/
theorem walk_tally (hq : 0 ≤ q) (l : List (I → ℝ≥0∞)) (w : I → ℝ≥0∞) (hΦ : ∀ u, Measurable (Φ u))
    (u : I) : walk g (l ++ [w]) Φ u q ≤ hop g w (fun y s => tally l q s * Φ y s) u q := by
  rw [hop_tally g l w hΦ u hq,walk_append]
  exact List.single_le_sum (fun _ _ => zero_le) _
    (List.mem_map_of_mem (List.mem_permutations'.mpr (List.Perm.refl l)))

/-- The total of a stage after a prefix, with the clocks of the prefix as a weight. -/
theorem mass_first (hq : 0 ≤ q) (l : List (I → ℝ≥0∞)) (hΦ : ∀ u, Measurable (Φ u)) :
    mass g α (l ++ [w]) Φ q ≤
      Adaptive.first g α w (fun x r => tally l q r * (Φ x r * Z g r)) q / Z g q :=
  ENNReal.div_le_div_right (start_mono fun a =>
    walk_tally g hq l w (measurable_stage g hΦ) a) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
end
