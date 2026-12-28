module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Window.Young

/-! The projection obtained from the finite window moves a
positive trial by at most its original distance from the vacuum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Gibbs.Window

open Split (Mask Core Base Outer separate paste radial density rim trial readings actual)
open Cross.Plane (State value agrees)

variable {n : ℕ} (S : Mask h) (hn : h ≤ n)

variable (g : Test (Patch n)) (hg : ∀ q, 0 < g q)
include hg

theorem projection_distance (hh : 1 ≤ h) :
    dist (vector h g) (vector h (compressed S hn g)) ≤ dist (vector h g) origin := by
  refine (sq_le_sq₀ dist_nonneg dist_nonneg).mp ?_
  rw [dist_eq_norm,dist_eq_norm,norm_sub_sq_real,norm_sub_sq_real,origin_norm,
    compressed_norm S hn g hh]
  linarith only [weighted S hn g hg]

theorem compressed_distance (hh : 1 ≤ h) :
    dist (vector h (compressed S hn g)) origin ≤ 2 * dist (vector h g) origin := by
  refine (dist_triangle _ (vector h g) _).trans ?_
  rw [two_mul,dist_comm _ (vector h g)]
  exact add_le_add (projection_distance S hn g hg hh) le_rfl

end Gibbs.Window

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
