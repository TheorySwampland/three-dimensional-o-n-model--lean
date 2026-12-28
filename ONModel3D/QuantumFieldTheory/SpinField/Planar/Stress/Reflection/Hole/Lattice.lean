module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Hole.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Hole.Pin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Hole.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Cover
import ONModel3D.StatisticalMechanics.Stiffness.Plane.Volume
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State

/-!
# Reading two angular fields on a finite free lattice

The harmonic estimate is taken against exactly the tilted partition
function on the retained graph. No factor depends on the relative angle.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Hole

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open MeasureTheory Filter NonGaussian
open scoped Topology

open Angle
open NonGaussian.Threshold (betaChi_pos)

variable {D B A : Finset Site} {t : ℝ}

private theorem sum_region_eq (h : A ⊆ D) (σ : Pattern 2 D) (z : Circle) :
    ∑ i ∈ region D A, XY.re (XY.points ↥D σ i / z) =
      source A z (fillRegion D XY.aligned σ) := by
  unfold source
  refine Finset.sum_bij (fun i _ => i.val) (fun _ hi => mem_region.mp hi)
    (fun _ _ _ _ h => Subtype.ext h) ?_ ?_
  · intro x hx
    exact ⟨⟨x, h hx⟩, mem_region.mpr hx, rfl⟩
  · intro i _
    rw [fillRegion, dite_eq_left i.property]
    rfl

private theorem weight_eq (D : Finset Site) (σ : Pattern 2 D) :
    ONModel3D.weight betaChi D 0 σ =
      Real.exp (LayerBridge.Capacity.exchange (start D) (stop D) (fun _ => betaChi) σ) := by
  rw [← Stiffness.PlaneSum.freeGraph_weight betaChi_pos.le D]
  change XY.angleWeight (Bridge.freeGraph betaChi_pos.le D).charge (fun _ => betaChi) 1 _ = _
  rw [← freeGraph_eq D betaChi_pos.le]
  simp only [LayerBridge.Capacity.exchange, XY.inner_eq]
  rfl

theorem joint_eq_tilted (hB : B ⊆ D) (hA : A ⊆ D) (t : ℝ) :
    joint t D B A = tilted (start D) (stop D) (fun _ => betaChi)
      (supported D B t) (supported D A t) := by
  rw [← pinField_region, ← pinField_region]
  funext z
  unfold joint tilted LeeYang.partition
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  have h₁ := turned_pin (region D B) t 1 σ
  rw [sum_region_eq hB] at h₁
  have h₀ : XY.im 1 = 0 := rfl
  simp only [turned, one_re, h₀, one_mul, zero_mul, add_zero] at h₁
  dsimp only
  rw [weight_eq, soft, soft, ← Real.exp_add, ← Real.exp_add, Stiffness.Slab.act,
    turned_pin, sum_region_eq hA, add_assoc]
  exact congrArg Real.exp (congrArg (_ + ·) (congrArg (· + _) h₁.symm))

theorem joint_profile (hB : B ⊆ D) (hA : A ⊆ D) (ht : 0 ≤ t) :
    Profile (joint t D B A) (latticeCross D (supported D B t) (supported D A t)) := by
  rw [joint_eq_tilted hB hA]
  exact tilted_profile (fun _ => betaChi_pos.le) (supported_nonneg _ _ ht) (supported_nonneg _ _ ht)

theorem cross_le_of_joint (hB : B ⊆ D) (hA : A ⊆ D) (ht : 0 ≤ t)
    {g : ℝ} (hg : g ≤ 1 / 8)
    (hm : (∫ z, XY.re z * joint t D B A z ∂XY.uniform) ≤
      g * ∫ z, joint t D B A z ∂XY.uniform) :
    latticeCross D (supported D B t) (supported D A t) ≤ 4 * g := by
  exact (joint_profile hB hA ht).le_of_moment
    (by rw [joint_eq_tilted hB hA]; exact continuous_tilted _ _ _ _ _) hg hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Hole
end
