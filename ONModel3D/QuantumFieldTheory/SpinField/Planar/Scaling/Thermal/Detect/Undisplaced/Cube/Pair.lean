module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Cube.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Wall

/-! The errors of a paired grid on the wall of a free cube are exponentially small. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root

open Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root

variable {β : ℝ}

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

variable {ν : Grid.Law} {γ c C a D q A K α κ M : ℝ} {r n m : ℕ} {h : ℕ → ℝ}

theorem Nets.pair_bound (N : Nets) (W : Grid.Window) (p : Part)
    {E F : Observable} (hn : N.length false = Mesh.length h n) (hm : N.length true = Mesh.length h m)
    (hadj : Adjacent h n m) (hr : 0 < r) (hM : 1 ≤ M) (hD : 0 ≤ D)
    (hν : Row β ν) (hp : ReverseAt β ν r γ c C)
    (hw : Heat.Weights γ c C a D q M)
    (he : Cutoff β ν r E (N.intensity true) a D q M)
    (hf : Cutoff β ν r F (N.intensity false) a D q M)
    (hx : ∀ b, PalmEstimate β (N.palmLaw b).toMeasure ν r (N.changes W ν p b) a D q M) :
    let B := Root.coefficient N.k D * (Mesh.length h m)⁻¹ ^ 3
    let Z := fun b => N.intensity b • mean (N.palmLaw b).toMeasure
      (fun ξ => total r (N.changes W ν p b ξ))
    prediction β (E - F) r + prediction β (Z true - Z false) r ≤
      B * Real.exp (-(Heat.rate γ c a * M ^ γ)) ∧
      3 * (N.intensity true * (D * M ^ q) + N.intensity false * (D * M ^ q)) ≤ B * M ^ q := by
  let S := N.intensity true + N.intensity false
  have hS : 0 ≤ S := add_nonneg (N.intensity_pos true).le (N.intensity_pos false).le
  have hB : (4 + 3 * D) * S ≤ Root.coefficient N.k D * (Mesh.length h m)⁻¹ ^ 3 := by
    refine (mul_le_mul_of_nonneg_left (N.intensity_sum hn hm hadj) (by positivity :
      0 ≤ 4 + 3 * D)).trans_eq ?_
    unfold Root.coefficient
    ring
  constructor
  · refine (prediction_pair hw hp hν hr (N.intensity_pos true) (N.intensity_pos false)
      he hf (hx true) (hx false)).trans ?_
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hS).trans hB)
      (Real.exp_pos _).le
  have hq : 0 ≤ M ^ q := Real.rpow_nonneg (zero_le_one.trans hM) _
  have ht : 3 * D * S ≤ Root.coefficient N.k D * (Mesh.length h m)⁻¹ ^ 3 :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) hS).trans hB
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ht hq)
  unfold S
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root
end
