module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Window.Slice

/-! Quadratic normalization of the finite conditional projection
in the actual plane norm, and action of the fixed-rim projection
on its range. -/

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

variable (g : Test (Patch n))

def compressed := project S hn (wave S hn) g

theorem compressed_positive (hg : ∀ q, 0 < g q) :
    ∀ q, 0 < compressed S hn g q :=
  factor_positive S hn (wave_pos S hn) hg

theorem compressed_norm (hh : 1 ≤ h) :
    ‖vector h (compressed S hn g)‖ ^ 2 =
      ⟪vector h g,vector h (compressed S hn g)⟫_ℝ := by
  let f := compressed S hn g
  rw [← real_inner_self_eq_norm_sq,← (rim S hh).inner_map_map,
    ← (rim S hh).inner_map_map (vector h g),L2.inner_def,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [vector_ae S hh f,vector_ae S hh g] with p hf hg
  have he := projection_test S hn (wave S hn) g (wave_unit S hn) (point S n p)
  rw [mean_radial,mean_radial] at he
  change ⟪rim S hh (vector h f) p,rim S hh (vector h f) p⟫_ℝ =
    ⟪rim S hh (vector h g) p,rim S hh (vector h f) p⟫_ℝ
  rw [hf,hg,real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,
    real_inner_smul_right]
  exact congrArg (fun t => density S p * (density S p * t)) he

theorem compressed_action (hh : 1 ≤ h) :
    actual hh (column S).project (vector h (compressed S hn g)) =
      vector h (readout S hn * compressed S hn g) := by
  rw [actual_project S hn hh,compressed,project_iterate]

end Gibbs.Window

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
