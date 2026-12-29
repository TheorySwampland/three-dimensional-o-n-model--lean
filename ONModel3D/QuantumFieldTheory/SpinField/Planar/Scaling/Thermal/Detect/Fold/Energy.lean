module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Box.Cube
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Box.Outside
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Report.Symmetry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Odd.Extension
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Energy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Cone
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Even.Energy
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State

/-!
# Positivity of the free Hamiltonian in folded coordinates

A bond and its reflected copy give one product of sums and one
product of oriented differences for each color. Nearest-neighbor
bonds cannot cross a site plane without meeting it.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Fold

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Fold
open Critical NonGaussian MeasureTheory Filter
open Shell (mirror mirror_nonneg)
open scoped Topology ENNReal

open Displacement.Odd

variable {β : ℝ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n r s m : ℕ}
    {X Y : Observable}

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open XY.Current (internalBonds mem_internal)
open scoped InnerProductSpace

def exponent (β : ℝ) (n : ℕ) :=
  β • ∑ e ∈ internalBonds (box n), product e.1 (target e)

theorem exponent_positive [Coupling β] (n : ℕ) : Positive (exponent β n) := by
  let A := ∑ e ∈ internalBonds (box n), product e.1 (target e)
  have h : Positive (A+A) := by
    unfold A
    conv => arg 1; rhs; rw [← sum_reflect]
    rw [← Finset.sum_add_distrib]
    refine Positive.sum fun e _ => ?_
    unfold product
    rw [add_add_add_comm]
    exact (positive_bond e _).add (positive_bond e _)
  have hh := Positive.smul (show 0 ≤ (1:ℝ)/2 by norm_num) h
  have he : (1/2:ℝ) • (A+A) = A := by
    rw [← two_smul ℝ, smul_smul]
    norm_num
  rw [he] at hh
  exact hh.smul (coupling_pos β).le

theorem exponent_eq (n : ℕ) (ω : SpinConfiguration 2) :
    exponent β n ω = Even.energy β (box n) (XY.point ∘ ω) := by
  simp only [exponent, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Finset.mul_sum, Even.energy,
    product_eq, Function.comp_apply]

theorem weight_exp (n : ℕ) (η : Pattern 2 (box n)) :
    ONModel3D.weight β (box n) 0 η =
      Real.exp (exponent β n (fillRegion (box n) (exterior 0) η)) := by
  let o : ↥(box n) := ⟨0, Displacement.origin_mem n⟩
  have hw := WallGate.induced_weight β o (Finset.Subset.refl (box n)) η
  rw [← Detect.Hole.kept_weight o (Finset.Subset.refl (box n)),
    Detect.Hole.kept_full] at hw
  rw [exponent_eq, ← Even.siteWeight_eq]
  refine hw.symm.trans ?_
  refine congrArg (Even.siteWeight β (box n)) (funext fun i => ?_)
  rw [Function.comp_apply, fillRegion, dite_eq_left i.property]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Fold
end
