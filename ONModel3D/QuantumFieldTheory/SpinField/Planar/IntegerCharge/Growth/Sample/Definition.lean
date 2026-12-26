module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Length.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Log
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Mesh.Normalization

/-! A unit comparable with the box unit at every spacing. Along
the chosen records it gives the axial two-point function at unit
distance the value one. No dilation ratio is prescribed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Sample

open Critical NonGaussian Threshold Filter MeasureTheory
open Scaling.Collision (UnitFn)
open Scaling.FirstZero.Orbit (Snapshot lawAt)
open Scaling.FirstZero.Return (Tail)
open Harmonic.Magnetic (mesh)

structure Calibrated (ν : History.State) (z : UnitFn) (E : Set ℕ) : Prop where
  free : IsFreeBoundaryState betaChi ν
  bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ a : Spacing,
    C⁻¹ ≤ (z a).val ^ 2 * boxDensity ν (meshRadius a) ∧
    (z a).val ^ 2 * boxDensity ν (meshRadius a) ≤ C
  axis : ∀ᶠ n : ℕ in atTop, n ∈ E → (z (mesh n)).val ^ 2 * axial ν (2^n) = 1

def Strict (μ : FieldLaw 2) : Prop :=
  ∀ e : SpinSpace 2, ‖e‖ = 1 → ∀ f : Fin 4 → RealTest, IsQuartet f →
    fourthCumulant μ e f < 0

variable {ν : History.State}

def base (hν : IsFreeBoundaryState betaChi ν) : UnitFn :=
  varianceUnit ν (Mesh.input_of_free hν).positive.twoPoint_nonneg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Sample
end
