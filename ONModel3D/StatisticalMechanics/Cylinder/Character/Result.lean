module

public import ONModel3D.StatisticalMechanics.Cylinder.Character.Group
public import ONModel3D.StatisticalMechanics.Cylinder.Character.Action
public import ONModel3D.StatisticalMechanics.Cylinder.Copy.Equiv
public import ONModel3D.StatisticalMechanics.Cylinder.Copy.Trace
public import ONModel3D.StatisticalMechanics.Cylinder.Fock.Multiplicity
import Mathlib.Tactic

/-! The character projections recover the finite-energy copy count
at each momentum and the oscillator branching multiplicity.
An extra symmetry may be inserted in the full energy level. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Character

open MeasureTheory Representation
open scoped InnerProductSpace ComplexConjugate

open Restriction Spectral

variable {N d L : ℕ+} {R : Action N d} {b : ℝ}

theorem layer_trace (hR : IsType R) (L : ℕ+) (β : ℝ) (hb : 0 < b) (E : ℝ)
    (A : Module.End ℂ (level N L β b E))
    (hA : ∀ g, A * action N L β b E g = action N L β b E g * A) :
    (∫ g, conj (LinearMap.trace ℂ _ (R g)) * LinearMap.trace ℂ _ (action N L β b E g * A)
      ∂haar (GroupO N)) = LinearMap.trace ℂ _ (post (W := level N L β b E) R (action N L β b E) A hA) := by
  have := finite_level N L β hb E
  exact group_trace (W := level N L β b E) (U := action N L β b E) hR
    (fun v => continuous_action v) A hA

theorem layer_rank (hR : IsType R) (L : ℕ+) (β : ℝ) (hb : 0 < b) (E : ℝ) :
    (∫ g, conj (LinearMap.trace ℂ _ (R g)) * LinearMap.trace ℂ _ (action N L β b E g)
      ∂haar (GroupO N)) = (Module.finrank ℂ (copies β b L R none {E}) : ℂ) := by
  have := finite_level N L β hb E
  rw [← (Copy.fullEquiv R L β b E).finrank_eq]
  exact group_rank (W := level N L β b E) (U := action N L β b E) hR
    (fun v => continuous_action v)

theorem block_rank (hR : IsType R) (L : ℕ+) (β : ℝ) (hb : 0 < b) (E : ℝ)
    (p : Option Momentum) :
    (∫ g, conj (LinearMap.trace ℂ _ (R g)) * LinearMap.trace ℂ _ (Copy.restricted N L β b E p g)
      ∂haar (GroupO N)) = (Module.finrank ℂ (copies β b L R p {E}) : ℂ) := by
  have := Copy.finite_block N L β hb E p
  rw [← (Copy.copiesEquiv R L β b E p).finrank_eq]
  exact group_rank (U := Copy.restricted N L β b E p) hR Copy.continuous_restricted

theorem oscillator_rank (hR : IsType R) (a : Occupation) :
    (∫ g : H N, conj (LinearMap.trace ℂ _ (R g.val)) * Fock.character a g ∂haar (H N)) =
      (multiplicity R a : ℂ) := by
  rw [Fock.multiplicity_eq R a]
  exact stabilizer_rank hR Fock.continuous_V

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Character
end
