module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Even.Double

/-!
# One and two pinned blocks after bond reflection
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Even

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist Filter MeasureTheory NonGaussian WallGate
open XY.Current (internalBonds mem_internal internal_mono)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open scoped Topology



namespace Half

variable (D : Half) {A B : Finset Site}

theorem reflected_mem (i : ↥D.left) :
    D.flip i.val ∈ A.image D.flip ↔ i.val ∈ A :=
  by simp [Finset.mem_image, D.flip_injective.eq_iff]

theorem left_not_mem (hB : B ⊆ D.left) (i : ↥D.left) : i.val ∉ B.image D.flip :=
  fun h => Finset.disjoint_left.mp D.disjoint i.property (Finset.image_subset_image hB h)

theorem right_not_mem (hA : A ⊆ D.left) (i : ↥D.left) : D.flip i.val ∉ A :=
  fun h => Finset.disjoint_left.mp D.disjoint (hA h) (Finset.mem_image.mpr ⟨_, i.property, rfl⟩)

theorem fixed_left (hB : B ⊆ D.left) (a b : Circle) (u : ↥D.full → Circle) :
    fixAngles (region D.full A ∪ region D.full (B.image D.flip))
        (fixAngles (region D.full A) (fun _ => a) (fun _ => b)) u ∘ D.leftIn =
      fixAngles (region D.left A) (fun _ => a) (u ∘ D.leftIn) := by
  funext i
  by_cases hi : i.val ∈ A <;> simp [fixAngles, leftIn, hi, D.left_not_mem hB i]

theorem fixed_right (hA : A ⊆ D.left) (a b : Circle) (u : ↥D.full → Circle) :
    fixAngles (region D.full A ∪ region D.full (B.image D.flip))
        (fixAngles (region D.full A) (fun _ => a) (fun _ => b)) u ∘ D.rightIn =
      fixAngles (region D.left B) (fun _ => b) (u ∘ D.rightIn) := by
  funext i
  simp [fixAngles, rightIn, D.right_not_mem hA i, D.reflected_mem i]

theorem fixed_seam (hA : Disjoint A D.face) (hB : Disjoint B D.face)
    (a b : Circle) (z : Pair ↥D.left) :
    seam (region D.left D.face) betaChi
      (fixAngles (region D.left A) (fun _ => a) z.1, fixAngles (region D.left B) (fun _ => b) z.2) =
      seam (region D.left D.face) betaChi z := by
  refine congrArg (betaChi * ·) (Finset.sum_congr rfl fun i hi => ?_)
  have ha := Finset.disjoint_left.mp hA.symm (mem_region.mp hi)
  have hb := Finset.disjoint_left.mp hB.symm (mem_region.mp hi)
  simp [fixAngles, ha, hb]

theorem joint_coupled (hA : A ⊆ D.left) (hB : B ⊆ D.left)
    (ha : Disjoint A D.face) (hb : Disjoint B D.face) (a b : Circle) :
    joint (region D.full A) (region D.full (B.image D.flip)) (siteWeight D.full)
        (fun _ => a) (fun _ => b) =
      coupled (region D.left D.face) betaChi
        (fun z => siteWeight D.left (fixAngles (region D.left A) (fun _ => a) z))
        (fun z => siteWeight D.left (fixAngles (region D.left B) (fun _ => b) z)) := by
  rw [joint, pinned, ← D.preserving.integral_comp', coupled]
  refine integral_congr_ae (.of_forall fun z => ?_)
  dsimp only
  rw [D.weight, D.fixed_left hB, D.fixed_right hA,
    show D.join z ∘ D.leftIn = z.1 from funext (D.join_left z),
    show D.join z ∘ D.rightIn = z.2 from funext (D.join_right z), D.fixed_seam ha hb a b z]

theorem fixed_empty (a : Circle) :
    (fun z => siteWeight D.left (fixAngles (region D.left ∅) (fun _ => a) z)) =
      siteWeight D.left := by
  funext z
  apply congrArg
  funext i
  simp [fixAngles]

theorem region_empty : region D.full ∅ = ∅ := by ext; simp

theorem pinned_left (hA : A ⊆ D.left) (ha : Disjoint A D.face) :
    pinned (region D.full A) (siteWeight D.full) 1 =
      coupled (region D.left D.face) betaChi (pinnedWeight (region D.left A) (siteWeight D.left))
        (siteWeight D.left) := by
  have h := D.joint_coupled hA (Finset.empty_subset D.left) ha (by simp) 1 1
  rw [Finset.image_empty, D.region_empty, D.fixed_empty] at h
  change joint _ _ _ 1 1 = _ at h
  rw [joint_one, Finset.union_empty] at h
  exact h

theorem pinned_right (hA : A ⊆ D.left) (ha : Disjoint A D.face) :
    pinned (region D.full (A.image D.flip)) (siteWeight D.full) 1 =
      pinned (region D.full A) (siteWeight D.full) 1 := by
  have h := D.joint_coupled (Finset.empty_subset D.left) hA (by simp) ha 1 1
  rw [D.region_empty, D.fixed_empty] at h
  change joint _ _ _ 1 1 = _ at h
  rw [joint_one, Finset.empty_union] at h
  rw [D.pinned_left hA ha,
    coupled_swap _ _ (continuous_pinnedWeight _ (continuous_siteWeight _)) (continuous_siteWeight _)]
  exact h

end Half

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Even
end
