module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Heated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Posterior.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Odd.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Report.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Main

/-! Pinning costs, local observables and sources with a power decay of all
their predictions, at one coupling. The costs are common to all rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Posterior

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Posterior
open Critical NonGaussian MeasureTheory Filter
open Shell (mirror mirror_nonneg)
open scoped Topology ENNReal

open QFTInfra.LatticeMaximalCorrelation (shift)
open StatisticalMechanics (move mem_move)

variable {β : ℝ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n r s k : ℕ}
  {X Y H : Observable} {A B C K p : ℝ}

open WallGate (Cost)

variable {b : ℕ}

structure Costs (β : ℝ) (b : ℕ) (C A : ℝ) : Prop where
  lower : 2 ≤ b
  pos : 0 < C
  exterior_pos : 0 < A
  inner : ∀ r : ℕ, b ≤ r → Cost β (box (4*r)) (box r) (cubeWall (4*r)) C
  outer : ∀ r : ℕ, b ≤ r → ∀ n : ℕ, 8*r ≤ n →
    Cost β (box n \ box (4*r)) (box n \ box (8*r)) (cubeWall (4*r+1)) A

theorem costs (ht : Current.BoundedTwist) : ∃ b C A, ∀ β : ℝ, Coupling β → Costs β b C A := by
  obtain ⟨C,hC,h⟩ := WallGate.heatedPinning ht
  refine ⟨2,C,C,fun β _ => ⟨le_rfl,hC,hC,?_,?_⟩⟩
  · exact fun r hr => (h β (coupling_pos β).le (coupling_le β) r (by omega)).1
  · exact fun r hr => (h β (coupling_pos β).le (coupling_le β) r (by omega)).2

structure Source (β : ℝ) (p K : ℝ) (r : ℕ) (X : Observable) extends Local r X where
  pos : 0 < K
  moment : (∫ ω, |X ω|^12 ∂(freeCube β r).toMeasure) ≤ K^12
  prediction_le : ∀ t : ℕ, r ≤ t → prediction β X t ≤ K * ((r:ℝ)/t)^p

theorem Local.wall (h : Local r X) (hr : 0 < r) : Local r (Report.wall β r X) :=
  ⟨(bounded_update h.bounded) _, (wall_dependsOn hr h.bounded.1 h.depends).mono
    (Finset.coe_subset.mpr Finset.sdiff_subset)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Posterior
end
