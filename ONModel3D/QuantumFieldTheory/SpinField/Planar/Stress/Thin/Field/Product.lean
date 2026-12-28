module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Family

/-! # Products of conditional pin densities -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist MeasureTheory Filter NonGaussian
open scoped Topology

namespace Field

variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K]
  {S T : Finset I} {U : (I → Circle) → ℝ}

theorem given_dep (S T : Finset I) (U : (I → Circle) → ℝ) (a b b' : I → Circle)
    (he : ∀ i ∈ T, b i = b' i) : given S T U a b = given S T U a b' := by
  rw [given, given, pinned_congr _ U he]
  unfold joint
  congr 1
  refine pinned_congr _ _ fun i hi => ?_
  by_cases hs : i ∈ S
  · simp [fixAngles, hs]
  · simp [fixAngles, hs, he i ((Finset.mem_union.mp hi).resolve_left hs)]

theorem average_given (hd : Disjoint S T) (hc : Continuous U) (hp : ∀ z, 0 < U z)
    (a : I → Circle) : Twist.average U (given S T U a) = marginal S U a := by
  unfold Twist.average marginal
  rw [← integral_pinned T hc (continuous_given S T hc hp a) (given_dep S T U a),
      pinned_integral hd hc a]
  simp only [given_mul S T hc hp, joint]

theorem given_product {D : K → Finset I} {G : K → (I → Circle) → ℝ}
    {A B : K → Finset I}
    (hd : Pairwise (fun k l => Disjoint (D k) (D l)))
    (hc : ∀ k, Continuous (G k))
    (hG : ∀ k z w, (∀ i ∈ D k, z i = w i) → G k z = G k w)
    (hS : ∀ k, S ∩ D k = A k) (hT : ∀ k, T ∩ D k = B k)
    (t : K → Circle) (a b : I → Circle) (ha : ∀ k, ∀ i ∈ A k, a i = t k) :
    given S T (fun z => ∏ k, G k z) a b =
      ∏ k, given (A k) (B k) (G k) (fun _ => t k) b := by
  simp only [given, joint, pinned_independent_prod hd hc hG, Finset.prod_div_distrib,
    Finset.union_inter_distrib_right, hS, hT]
  congr 1
  refine Finset.prod_congr rfl fun k _ => pinned_congr _ _ fun i hi => ?_
  by_cases hs : i ∈ A k
  · have hu := (Finset.mem_inter.mp ((hS k).symm ▸ hs : i ∈ S ∩ D k)).1
    simp [fixAngles, hs, hu, ha k _ hs]
  · have ht := (Finset.mem_union.mp hi).resolve_left hs
    have hu := (Finset.mem_inter.mp ((hT k).symm ▸ ht : i ∈ T ∩ D k)).2
    have hx : i ∉ S := fun h => hs ((hS k) ▸ Finset.mem_inter.mpr ⟨h, hu⟩)
    simp [fixAngles, hs, hx]

end Field

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin
end
