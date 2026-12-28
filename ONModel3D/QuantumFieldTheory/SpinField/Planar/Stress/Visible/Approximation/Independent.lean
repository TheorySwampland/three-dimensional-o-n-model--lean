module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Wall.Definition

/-! # The joint density on independent angular components -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Wall

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Filter NonGaussian WallGate
open scoped Topology

open LayerBridge.Twist

variable {I : Type} [Fintype I] [DecidableEq I] {L R S T : Finset I}
  {U V : (I → Circle) → ℝ}

private theorem kept (hd : Disjoint L T) (hU : DependsOn U (L : Set I))
    (S : Finset I) (x : I → Circle) :
    pinned (S ∪ T) U x = pinned S U x := by
  refine integral_congr_ae (ae_of_all _ fun z => hU ?_)
  intro i hi
  simp [fixAngles, Finset.disjoint_left.mp hd hi]

theorem marginal_mul (hu : Continuous U) (hv : Continuous V)
    (_hpos : ∀ z, 0 < U z) (_hpos' : ∀ z, 0 < V z)
    (hd : Disjoint L R) (hS : S ⊆ L) (hT : T ⊆ R)
    (hU : DependsOn U (L : Set I)) (hV : DependsOn V (R : Set I)) (x : I → Circle) :
    marginal (S ∪ T) (fun z => U z * V z) x = marginal S U x * marginal T V x := by
  have hp := pinned_split (O := L) (T := ∅) (W := fun z => U z * V z)
    (A := S ∪ T) (Finset.empty_subset _) hu hv (fun _ => rfl)
    (fun _ _ h => hU fun i hi => h i (Finset.mem_union_left _ hi))
    (fun _ _ h => hV fun i hi => h i (Finset.disjoint_left.mp hd.symm hi)) x
  rw [marginal, marginal, marginal, div_mul_div_comm,
    integral_independent hd hu hv (fun _ _ h => hU h) (fun _ _ h => hV h), hp,
    kept (hd.mono_right hT) hU, Finset.union_comm S T, kept (hd.symm.mono_right hS) hV]

theorem marginal_single (hu : Continuous U) (hv : Continuous V)
    (hpos : ∀ z, 0 < U z) (hpos' : ∀ z, 0 < V z)
    (hd : Disjoint L R) (hS : S ⊆ L)
    (hU : DependsOn U (L : Set I)) (hV : DependsOn V (R : Set I)) (x : I → Circle) :
    marginal S (fun z => U z * V z) x = marginal S U x := by
  have h := marginal_mul hu hv hpos hpos' hd hS (Finset.empty_subset _) hU hV x
  have he : marginal ∅ V x = 1 := by
    rw [marginal, pinned_empty hv, div_self (total_pos hv hpos').ne']
  rw [Finset.union_empty, he, mul_one] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Wall
end
