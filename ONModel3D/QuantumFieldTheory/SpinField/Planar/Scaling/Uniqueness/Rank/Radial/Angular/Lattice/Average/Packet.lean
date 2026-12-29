module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Average.Words
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Average.Frame
import Mathlib.Tactic.Ring

/-! # Integrable readings of a pair of moving words -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice

open MeasureTheory StatisticalMechanics
open Thermal.Infrared.Replica.Matching (charge)

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsFiniteMeasure μ] {α : ℝ}

theorem Packet.integrable_sample (P : Packet α μ) (ξ : Probe) :
    Integrable (P.sample ξ) μ := by
  let w (x : X) := P.weight x * (ξ.multiplier (P.left.z x) * ξ.multiplier (P.right.z x))
  have hm : Continuous w := P.continuous.mul
    ((P.left.multiplier_continuous ξ).mul (P.right.multiplier_continuous ξ))
  have hw : Integrable w μ := by
    obtain ⟨C, hc⟩ := P.bounded
    obtain ⟨D, hd⟩ := P.left.multiplier_bounded ξ
    obtain ⟨E, he⟩ := P.right.multiplier_bounded ξ
    apply Integrable.of_bound hm.aestronglyMeasurable (C * (D * E))
    refine .of_forall fun x => ?_
    unfold w
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul (hc x)
      (mul_le_mul (hd x) (he x) (abs_nonneg _) ((abs_nonneg _).trans (hd x)))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) ((abs_nonneg _).trans (hc x))
  have hi := words P.left.q P.right.q (P.left.sites ξ) (P.right.sites ξ) hw
  apply hi.congr
  refine .of_forall fun x => ?_
  ext z
  simp only [sample, Track.read, Probe.read, Track.sheet, Probe.mode,
    ContinuousMap.smul_apply, smul_eq_mul, tensor_apply, w]
  ring_nf
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice
end
