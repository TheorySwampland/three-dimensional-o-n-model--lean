module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Setup
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Circle

/-! Read the two real components of the prescribed raw lattice field
as one complex XY sum with the same unit and cell volume. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision

open Critical NonGaussian StatisticalMechanics.PhaseDiagram
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)

theorem hasSum_magnetic {S : LatticeFamily} (hS : IsRawField S) (z : UnitFn) (a : Spacing)
    (σ : SpinConfiguration 2) (f : RealTest) :
    HasSum (fun x : Site => ((a.val ^ 3 * (z a).val * f (latticePoint a.val x) : ℝ) : ℂ) *
      (XY.point (σ x) : ℂ)) (magnetic ((z a).val • S a σ) f) := by
  have h (i : Fin (2 : ℕ+)) := Complex.hasSum_ofReal.mpr
    ((lattice_scaled hS z a).2 σ (componentTest i f))
  apply ((h 0).add ((h 1).mul_left Complex.I)).congr_fun
  intro x
  have he : (XY.point (σ x) : ℂ) = ((σ x).val 0 : ℂ) + (σ x).val 1 * Complex.I := rfl
  rw [inner_componentTest, inner_componentTest, he,
    show latticePoint a.val x = (fun i => a.val * (x i : ℝ)) by rfl]
  simp only [Complex.ofReal_mul]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision
