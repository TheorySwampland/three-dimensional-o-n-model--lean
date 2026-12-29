module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Box.Outside
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Box.Cube
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Transfer.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Even.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Even.Covariance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Definition
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Orientation

/-!
# Scalar readings on the angular half-box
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

variable {X : Observable} {Λ : Finset Site}

namespace Half

open Stress.Fixed.Construction.Displacement.Even.Half

variable (D : Half)

/-- Free law in the entire doubled box. -/
def law (β : ℝ) := volumeLaw (N := 2) β D.full 0 (exterior 0)

theorem average_law (o : ↥D.full) (hX : Continuous X) (hs : DependsOn X (D.full : Set Site)) :
    (∫ σ, X σ ∂(Half.law D β).toMeasure) = Twist.average (siteWeight β D.full)
        (sample D.full X) := by
  have h := average_induced β o (Finset.Subset.refl D.full) hX hs
  rw [← Hole.kept_weight o (Finset.Subset.refl D.full), Hole.kept_full] at h
  exact h.symm

theorem integral_left (o : ↥D.full) (hX : Continuous X) (hs : DependsOn X (D.left : Set Site)) :
    let F := sample D.left X
    let W := siteWeight β D.left
    let T := region D.left D.face
    (∫ σ, X σ ∂(Half.law D β).toMeasure) = coupled T β (F*W) W / coupled T β W W := by
  intro F W T
  rw [(Half.average_law D) o hX (by intro σ τ h; exact hs (fun _ hi => h _ (D.left_full hi))),
      Twist.average,
    (Half.partition D), ← D.preserving.integral_comp']
  refine congrArg (· / coupled T β W W) (integral_congr_ae (.of_forall fun z => ?_))
  dsimp only
  rw [D.sample_left hs, (Half.weight_join D), Pi.mul_apply]
  unfold F W T
  ring

theorem integral_pair (o : ↥D.full) (hX : Continuous X) (hs : DependsOn X (D.left : Set Site)) :
    let F := sample D.left X
    let W := siteWeight β D.left
    let T := region D.left D.face
    (∫ σ, X σ * D.turn X σ ∂(Half.law D β).toMeasure) =
      coupled T β (F*W) (F*W) / coupled T β W W := by
  intro F W T
  have hh : DependsOn (X * D.turn X) (D.full : Set Site) := by
    intro σ τ h
    rw [Pi.mul_apply, Pi.mul_apply, hs (fun _ hi => h _ (D.left_full hi)), D.depends_turn hs h]
  change (∫ σ, (X * D.turn X) σ ∂(Half.law D β).toMeasure) = _
  rw [(Half.average_law D) o (hX.mul (D.continuous_turn hX)) hh, Twist.average,
    (Half.partition D), ← D.preserving.integral_comp']
  refine congrArg (· / coupled T β W W) (integral_congr_ae (.of_forall fun z => ?_))
  change sample D.full X (D.join z) * sample D.full (D.turn X) (D.join z) *
      siteWeight β D.full (D.join z) = _
  rw [D.sample_left hs, D.sample_right hs, (Half.weight_join D)]
  simp only [Pi.mul_apply]
  unfold F W T
  ring

end Half

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Even
end
