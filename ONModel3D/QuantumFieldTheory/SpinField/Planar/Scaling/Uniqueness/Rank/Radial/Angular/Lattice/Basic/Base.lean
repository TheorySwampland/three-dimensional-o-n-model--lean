module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Square
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Trig
import Mathlib.Tactic.Ring

/-! # The antisymmetric reading of a single magnetic sheet

Subtract the vacuum in the opposite order to put the replica
difference into the cone of squares. The scalar combines the wedge
normalization and the positive conversion from sites to cylinders. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Thermal.Dose.Neutral
open Thermal.Infrared.Replica.Matching (charge)
open Stress.Insertion.Radial.Buffer (mass_pos)

def base (Δ : ℝ) (a : Sheet) (ξ : Probe) : DoubleAngle :=
  ((Real.sqrt 2)⁻¹ * (a.mass Δ)⁻¹) • (tensor 1 (ξ.read a) - tensor (ξ.read a) 1)

theorem sheet_mass_pos (Δ : ℝ) (a : Sheet) : 0 < a.mass Δ :=
  Finset.prod_pos fun i _ => mass_pos _ (a.good.2.1 i)

theorem multiplier_nonneg (ξ : Probe) (a : Sheet) :
    0 ≤ ξ.multiplier a.z :=
  Finset.prod_nonneg fun _ _ => ξ.nonneg _

theorem square_scale {F : DoubleAngle} (h : Replica.Square F) {c : ℝ} (hc : 0 ≤ c) :
    Replica.Square (c • F) := by
  obtain ⟨f,hf⟩ := h
  refine ⟨Real.sqrt c • f, fun x y => ?_⟩
  rw [ContinuousMap.smul_apply, hf, ContinuousMap.smul_apply, ContinuousMap.smul_apply]
  simp only [smul_eq_mul]
  rw [mul_mul_mul_comm (Real.sqrt c), Real.mul_self_sqrt hc]

theorem square_base (Δ : ℝ) (a : Sheet) (ξ : Probe) : Replica.Square (-(base Δ a ξ)) := by
  let c := (Real.sqrt 2)⁻¹ * (a.mass Δ)⁻¹
  let p := charge a.q (ξ.site ∘ a.z)
  have hc : 0 ≤ c := mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
    (inv_nonneg.mpr (sheet_mass_pos Δ a).le)
  have he : -(base Δ a ξ) = (2*c*ξ.multiplier a.z) • Replica.difference p := by
    ext z
    simp only [base, tensor_apply, Probe.read, Probe.mode, ContinuousMap.neg_apply,
      ContinuousMap.smul_apply, ContinuousMap.sub_apply, ContinuousMap.one_apply,
      Replica.difference, ContinuousMap.coe_mk, smul_eq_mul, c, p, test]
    ring
  rw [he]
  exact square_scale (Replica.square_difference p)
    (mul_nonneg (mul_nonneg zero_le_two hc) (multiplier_nonneg ξ a))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice
end
