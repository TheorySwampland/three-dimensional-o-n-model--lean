module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Contain

/-! The redrawn finite-window density is the exterior Haar
average times the original conditional core density. -/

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

namespace Gibbs

open Split (Mask Core Base Outer separate paste radial density rim trial readings)

variable (S : Mask h)

variable {n : ℕ} (hn : h ≤ n)

def coreWeight : Test (Patch n) :=
  let r := (separate S).continuous.comp (small hn).continuous
  ⟨fun q => root S (separate S (small hn q)).1 (separate S (small hn q)).2 ^ 2,
    (((root S).continuous.comp r.fst).eval r.snd).pow 2⟩

theorem coreWeight_pos (q : Config (Patch n)) : 0 < coreWeight S hn q :=
  sq_pos_of_pos (root_pos S _ _)

theorem coreWeight_coord (σ : Angle) :
    coreWeight S hn (coord n σ) = root S (view S σ).1 (view S σ).2 ^ 2 := by
  simp only [coreWeight,ContinuousMap.coe_mk,small_coord,view]

theorem coreWeight_at (σ : Angle) (x : Config (Core S)) :
    coreWeight S hn (substitute (coreIn S hn) (coord n σ,x)) =
      likelihood S (σ,x) := by
  rw [← embedding,coreWeight_coord,view_replace]
  rfl

def reweighted : Test (Patch n) :=
  mean (coreIn S hn) (marginal n) * coreWeight S hn

theorem reweighted_pos (q : Config (Patch n)) : 0 < reweighted S hn q :=
  mul_pos (mean_positive _ (marginal_pos n) _) (coreWeight_pos S hn _)

end Gibbs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
