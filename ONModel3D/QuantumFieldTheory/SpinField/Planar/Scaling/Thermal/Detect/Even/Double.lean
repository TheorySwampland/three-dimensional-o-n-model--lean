module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Even.Double
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Even.Energy
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Product angle measure in the reflection coordinates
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

variable (D : Half)

theorem weight (u : ↥D.full → Circle) :
    siteWeight β D.full u =
      siteWeight β D.left (u ∘ D.leftIn) * siteWeight β D.left (u ∘ D.rightIn) *
        Real.exp (seam (region D.left D.face) β (u ∘ D.leftIn, u ∘ D.rightIn)) := by
  obtain ⟨f, hf⟩ := D.extend u
  rw [← funext hf, siteWeight_eq, (Half.full_energy D), Real.exp_add, Real.exp_add,
    ← siteWeight_eq, ← siteWeight_eq]
  rfl

theorem weight_join (z : Pair ↥D.left) :
    siteWeight β D.full (D.join z) =
      siteWeight β D.left z.1 * siteWeight β D.left z.2 *
        Real.exp (seam (region D.left D.face) β z) := by
  rw [(Half.weight D), show D.join z ∘ D.leftIn = z.1 from funext (D.join_left z),
    show D.join z ∘ D.rightIn = z.2 from funext (D.join_right z)]

theorem kept_left (u : ↥D.full → Circle) :
    graphWeight (Angle.start D.full) (Angle.stop D.full) (Hole.kept β D.full D.left) u =
      siteWeight β D.left (u ∘ D.leftIn) := by
  obtain ⟨f, hf⟩ := D.extend u
  rw [← funext hf, kept_eq D.left_full, ← siteWeight_eq]
  rfl

theorem partition :
    (∫ u, siteWeight β D.full u ∂XY.product ↥D.full) =
      coupled (region D.left D.face) β (siteWeight β D.left) (siteWeight β D.left) := by
  rw [← D.preserving.integral_comp' (siteWeight β D.full)]
  exact integral_congr_ae (.of_forall (Half.weight_join D))

end Half

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Even
end
