module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Window.Point

/-! Finite conditional projections act by rank one on every
interior Haar fiber of the magnetic disintegration. -/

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

abbrev vector (h : ℕ) (f : Test (Patch n)) := trial h (observable f)

theorem vector_ae (hh : 1 ≤ h) (f : Test (Patch n)) :
    ∀ᵐ p ∂Split.law S, rim S hh (vector h f) p =
      density S p • lift (radial S (observable f) p) := by
  rw [vector,Split.identify S hh (on_plane f)]
  exact Split.profile_ae S _

theorem radial_project (f g : Test (Patch n)) (p : Base S) :
    radial S (observable (project S hn f g)) p =
      mean (coreIn S hn) (f*g) (point S n p) • radial S (observable f) p := by
  refine ContinuousMap.ext fun x => ?_
  change f (coord n (paste S (p,x))) * mean (coreIn S hn) (f*g) (coord n (paste S (p,x))) =
    mean (coreIn S hn) (f*g) (point S n p) * f (coord n (paste S (p,x)))
  rw [← point_replace S hn,mean_at,mul_comm]

theorem vector_project (hh : 1 ≤ h) (f g : Test (Patch n)) :
    ∀ᵐ p ∂Split.law S, rim S hh (vector h (project S hn f g)) p =
      ⟪lift (radial S (observable f) p),rim S hh (vector h g) p⟫_ℝ •
        lift (radial S (observable f) p) := by
  filter_upwards [vector_ae S hh (project S hn f g),vector_ae S hh g] with p ha hb
  rw [ha,hb,radial_project,mean_radial,map_smul,real_inner_smul_right,smul_smul]

theorem actual_project (hh : 1 ≤ h) (g : Test (Patch n)) :
    actual hh (column S).project (vector h g) = vector h (project S hn (home S hn) g) := by
  apply (rim S hh).injective
  apply Lp.ext
  filter_upwards [vector_project S hn hh (home S hn) g,
    Split.actual_ae hh (column S).project (vector h g)] with p ha hb
  have he : radial S (observable (home S hn)) p = root S p.2 := ContinuousMap.ext (home_on S hn p)
  rw [ha,hb,he]
  rfl

end Gibbs.Window

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
