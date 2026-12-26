module

public import ONModel3D.StatisticalMechanics.Cylinder.Character.Schur
public import ONModel3D.StatisticalMechanics.Cylinder.Restriction.Retract
import Mathlib.Tactic

/-! Trace projections on the full orthogonal group and on the
subgroup fixing the first spin axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Character

open MeasureTheory Representation
open scoped InnerProductSpace ComplexConjugate

open Restriction

theorem continuous_trace {X V : Type} [TopologicalSpace X] [NormedAddCommGroup V]
    [NormedSpace ℂ V] [FiniteDimensional ℂ V] {A : X → Module.End ℂ V}
    (hA : ∀ x, Continuous (fun g => A g x)) :
    Continuous fun g => LinearMap.trace ℂ _ (A g) := by
  let b := Module.finBasis ℂ V
  simp_rw [trace_coords b]
  exact continuous_finsetSum _ fun i _ =>
    (b.coord i).continuous_of_finiteDimensional.comp (hA _)

variable {N d : ℕ+} {R : Action N d}
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]

theorem continuous_restrict (hR : IsType R) (x : Carrier d) :
    Continuous fun g => restrict R g x :=
  (hR.2.1 x).comp continuous_subtypeVal

theorem group_trace (hR : IsType R) {U : Representation ℂ (GroupO N) W}
    (hU : ∀ y, Continuous (fun g => U g y)) (A : Module.End ℂ W)
    (hA : ∀ g, A * U g = U g * A) :
    (∫ g, conj (LinearMap.trace ℂ _ (R g)) * LinearMap.trace ℂ _ (U g * A) ∂haar (GroupO N)) =
      LinearMap.trace ℂ _ (post R U A hA) :=
  schur hR.2.1 hR.2.2 hU A hA

theorem group_rank (hR : IsType R) {U : Representation ℂ (GroupO N) W}
    (hU : ∀ y, Continuous (fun g => U g y)) :
    (∫ g, conj (LinearMap.trace ℂ _ (R g)) * LinearMap.trace ℂ _ (U g) ∂haar (GroupO N)) =
      (Module.finrank ℂ (IntertwiningMap R U) : ℂ) :=
  rank hR.2.1 hR.2.2 hU

theorem stabilizer_trace (hR : IsType R) {U : Representation ℂ (H N) W}
    (hU : ∀ y, Continuous (fun g => U g y)) (A : Module.End ℂ W)
    (hA : ∀ g, A * U g = U g * A) :
    (∫ g : H N, conj (LinearMap.trace ℂ _ (R g.val)) * LinearMap.trace ℂ _ (U g * A)
      ∂haar (H N)) = LinearMap.trace ℂ _ (post (restrict R) U A hA) :=
  schur (continuous_restrict hR) (fun g => hR.2.2 g.val) hU A hA

theorem stabilizer_rank (hR : IsType R) {U : Representation ℂ (H N) W}
    (hU : ∀ y, Continuous (fun g => U g y)) :
    (∫ g : H N, conj (LinearMap.trace ℂ _ (R g.val)) * LinearMap.trace ℂ _ (U g)
      ∂haar (H N)) = (Module.finrank ℂ (IntertwiningMap (restrict R) U) : ℂ) :=
  rank (continuous_restrict hR) (fun g => hR.2.2 g.val) hU

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Character
end
