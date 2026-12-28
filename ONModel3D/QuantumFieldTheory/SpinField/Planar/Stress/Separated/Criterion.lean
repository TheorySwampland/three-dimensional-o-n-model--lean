module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Difference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Reduction

/-!
# A value and bound criterion for separated lattice limits

For the basic schedules, identification of the limiting kernel is needed
only at order zero. A family of uniform estimates on the same lattice words
then suffices to identify every derivative and to handle all schedules.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Critical.Interaction Filter MeasureTheory QFTInfra.Foundation
open scoped Topology ContDiff

variable (ν : ProbabilityMeasure (SpinConfiguration 2)) (Δ B : ℝ) (z : Spacing → Spacing)
    (D : Calibration) (K : Correlations)

/-- Only the values of the words have to be identified along moving
centers. There is no difference quotient in this statement. -/
def BasicValue : Prop :=
  ∀ a : ℕ → Spacing, Vanishing a → ∀ (n : ℕ) (s : Fin n → Slot),
    (∀ i, Allowed D a (s i)) → (∀ i c, BasicWidth (slotWidth (s i) c)) →
    ∀ (x : ℕ → Fin n → Site) (y : Config 2 n), Function.Injective y →
      Tendsto (fun k => position (a k) ∘ x k) atTop (𝓝 y) →
      Tendsto (fun k => word ν Δ B z D (a k) k s (x k)) atTop
        (𝓝 ((∏ i, coefficient D (s i)) * K n (label ∘ s) y))

/-- The bound involves no continuum kernel. The constant can depend on
the list of differences, the compact set and the chosen sequence of words. -/
def BasicBound : Prop :=
  ∀ a : ℕ → Spacing, Vanishing a → ∀ (n : ℕ) (s : Fin n → Slot),
    (∀ i, Allowed D a (s i)) → (∀ i c, BasicWidth (slotWidth (s i) c)) →
    ∀ p I, Difference.LocallyBounded a (fun k => word ν Δ B z D (a k) k s) (p :: p :: I)

variable {ν Δ B z D K}

/-- Upgrade the zero-order convergence before the common width extraction. -/
theorem basicSeparated_of_value_bound
    (hK : ∀ n u, ContDiffOn ℝ ∞ (K n u) {x | Function.Injective x})
    (hv : BasicValue ν Δ B z D K) (hb : BasicBound ν Δ B z D) : BasicSeparated ν Δ B z D K := by
  intro a ha n s hs hW I
  exact Difference.Converges.all (F := fun k => word ν Δ B z D (a k) k s)
    (c := ∏ i, coefficient D (s i)) (hv a ha n s hs hW) ha (hK n (label ∘ s))
    (hb a ha n s hs hW) I

/-- A sufficient condition for the separated part of the lattice realization. -/
theorem separated_of_value_bound (hD : Calibrated ν Δ B z D)
    (hK : ∀ n u, ContDiffOn ℝ ∞ (K n u) {x | Function.Injective x})
    (hv : BasicValue ν Δ B z D K) (hb : BasicBound ν Δ B z D)
    {a : ℕ → Spacing} (ha : Vanishing a) : Separated ν Δ B z D K a :=
  separated_of_basic hD hK (basicSeparated_of_value_bound hK hv hb) ha

/-- Neither a convergence rate nor an additional bound at collisions is
hidden in the two criteria. -/
theorem separated_iff_value_bound (hD : Calibrated ν Δ B z D)
    (hK : ∀ n u, ContDiffOn ℝ ∞ (K n u) {x | Function.Injective x}) :
    (∀ a : ℕ → Spacing, Vanishing a → Separated ν Δ B z D K a) ↔
      BasicValue ν Δ B z D K ∧ BasicBound ν Δ B z D := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun ⟨hv, hb⟩ _ => separated_of_value_bound hD hK hv hb⟩
  · intro a ha n s hs _
    exact alongCenters_of_separated hK (h a ha) hs []
  · intro a ha n s hs _ p I L hL hi
    obtain ⟨C, hC⟩ := bounded_meshDifferences hK (h a ha) hs (p :: p :: I) hL hi
    refine ⟨|C|, abs_nonneg _, ?_⟩
    filter_upwards [eventually_meshFilter.mp (eventually_map.mp hC)] with k hk
    intro x hx
    simpa only [Function.comp_apply, Real.norm_eq_abs] using (hk x hx).trans (le_abs_self C)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
