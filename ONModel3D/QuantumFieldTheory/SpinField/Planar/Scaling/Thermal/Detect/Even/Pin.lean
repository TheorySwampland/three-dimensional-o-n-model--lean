module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Even.Pin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Even.Double

/-!
# One and two pinned blocks after bond reflection
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Even

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Even
open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist Filter MeasureTheory NonGaussian WallGate
open XY.Current (internalBonds mem_internal internal_mono)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open scoped Topology

variable {β : ℝ}

namespace Half

open Stress.Fixed.Construction.Displacement.Even.Half

variable (D : Half) {A B : Finset Site}

theorem fixed_seam (hA : Disjoint A D.face) (hB : Disjoint B D.face)
    (a b : Circle) (z : Pair ↥D.left) :
    seam (region D.left D.face) β
      (fixAngles (region D.left A) (fun _ => a) z.1, fixAngles (region D.left B) (fun _ => b) z.2) =
      seam (region D.left D.face) β z := by
  refine congrArg (β * ·) (Finset.sum_congr rfl fun i hi => ?_)
  have ha := Finset.disjoint_left.mp hA.symm (mem_region.mp hi)
  have hb := Finset.disjoint_left.mp hB.symm (mem_region.mp hi)
  simp [fixAngles, ha, hb]

theorem joint_coupled (hA : A ⊆ D.left) (hB : B ⊆ D.left)
    (ha : Disjoint A D.face) (hb : Disjoint B D.face) (a b : Circle) :
    joint (region D.full A) (region D.full (B.image D.flip)) (siteWeight β D.full)
        (fun _ => a) (fun _ => b) =
      coupled (region D.left D.face) β
        (fun z => siteWeight β D.left (fixAngles (region D.left A) (fun _ => a) z))
        (fun z => siteWeight β D.left (fixAngles (region D.left B) (fun _ => b) z)) := by
  rw [joint, pinned, ← D.preserving.integral_comp', coupled]
  refine integral_congr_ae (.of_forall fun z => ?_)
  dsimp only
  rw [(Half.weight D), D.fixed_left hB, D.fixed_right hA,
    show D.join z ∘ D.leftIn = z.1 from funext (D.join_left z),
    show D.join z ∘ D.rightIn = z.2 from funext (D.join_right z), (Half.fixed_seam D) ha hb a b z]

theorem fixed_empty (a : Circle) :
    (fun z => siteWeight β D.left (fixAngles (region D.left ∅) (fun _ => a) z)) =
      siteWeight β D.left := by
  funext z
  apply congrArg
  funext i
  simp [fixAngles]

theorem pinned_left (hA : A ⊆ D.left) (ha : Disjoint A D.face) :
    pinned (region D.full A) (siteWeight β D.full) 1 =
      coupled (region D.left D.face) β (pinnedWeight (region D.left A) (siteWeight β D.left))
        (siteWeight β D.left) := by
  have h := (Half.joint_coupled (β := β) D) hA (Finset.empty_subset D.left) ha (by simp) 1 1
  rw [Finset.image_empty, D.region_empty, (Half.fixed_empty D)] at h
  change joint _ _ _ 1 1 = _ at h
  rw [joint_one, Finset.union_empty] at h
  exact h

theorem pinned_right (hA : A ⊆ D.left) (ha : Disjoint A D.face) :
    pinned (region D.full (A.image D.flip)) (siteWeight β D.full) 1 =
      pinned (region D.full A) (siteWeight β D.full) 1 := by
  have h := (Half.joint_coupled (β := β) D) (Finset.empty_subset D.left) hA (by simp) ha 1 1
  rw [D.region_empty, (Half.fixed_empty D)] at h
  change joint _ _ _ 1 1 = _ at h
  rw [joint_one, Finset.empty_union] at h
  rw [(Half.pinned_left D) hA ha,
    coupled_swap _ _ (continuous_pinnedWeight _ (continuous_siteWeight _))
        (continuous_siteWeight _)]
  exact h

end Half

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Even
end
