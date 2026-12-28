module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Odd.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Main

/-!
# Multiscale estimates for conditional moments

Costs are taken at every radius above a fixed cutoff. The input is
a single test with bounded twelfth moment and a power estimate for
its first absolute prediction.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Posterior

open Critical NonGaussian MeasureTheory Filter
open Shell (mirror mirror_nonneg)
open scoped Topology ENNReal


open QFTInfra.LatticeMaximalCorrelation (shift)
open StatisticalMechanics (move mem_move)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n r s k : ℕ}
  {X Y H : Observable} {A B C K p : ℝ}


open WallGate (Cost)
open Displacement.Report (wall)

variable {b : ℕ}

structure Costs (b : ℕ) (C A : ℝ) : Prop where
  lower : 2 ≤ b
  pos : 0 < C
  exterior_pos : 0 < A
  inner : ∀ r : ℕ, b ≤ r → Cost betaChi (box (4*r)) (box r) (cubeWall (4*r)) C
  outer : ∀ r : ℕ, b ≤ r → ∀ n : ℕ, 8*r ≤ n →
    Cost betaChi (box n \ box (4*r)) (box n \ box (8*r)) (cubeWall (4*r+1)) A

theorem costs (ht : Current.BoundedTwist) : ∃ b C A, Costs b C A := by
  obtain ⟨C,hC,h⟩ := WallGate.cost_inner ht
  obtain ⟨A,hA,h'⟩ := WallGate.cost_outer ht
  obtain ⟨b,hb⟩ := eventually_atTop.mp h'
  refine ⟨max b 2,C,A,le_max_right _ _,hC,hA,?_,?_⟩
  · exact fun r hr => h r ((le_max_right _ _).trans hr)
  · exact fun r hr => hb r ((le_max_left _ _).trans hr)

structure Local (r : ℕ) (X : Observable) : Prop where
  bounded : IsBoundedObservable X
  depends : DependsOn X (box r : Set Site)

structure Source (p K : ℝ) (r : ℕ) (X : Observable) extends Local r X where
  pos : 0 < K
  moment : (∫ ω, |X ω|^12 ∂(freeCube r).toMeasure) ≤ K^12
  prediction_le : ∀ t : ℕ, r ≤ t → prediction X t ≤ K * ((r:ℝ)/t)^p

theorem Local.mono (h : Local r X) (hs : r ≤ s) : Local s X :=
  ⟨h.bounded, dependsOn_box_mono hs h.depends⟩

theorem Local.wall (h : Local r X) (hr : 0 < r) : Local r (wall r X) :=
  ⟨h.bounded.gibbsAverage _, (wall_dependsOn hr h.bounded.1 h.depends).mono
    (Finset.coe_subset.mpr Finset.sdiff_subset)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Posterior
end
