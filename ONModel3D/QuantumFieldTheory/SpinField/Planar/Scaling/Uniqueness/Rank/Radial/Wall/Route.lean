module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Route.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Route.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Route.Path

/-! Local comparison of a fixed spin dipole against actual nearest-neighbor
bonds in the infinite free state. The exponent loss is arbitrarily small. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall

open StatisticalMechanics MeasureTheory
open NonGaussian (betaChi)

variable {ν : Thermal.Bond.State}

open Thermal.Bond.Single.Germ (Comparison)

theorem Route.free {δ : ℝ} (hν : IsFreeBoundaryState betaChi ν)
    (I : Finset Site) (hd : 0 < δ) (hd' : δ < 1) : Comparison ν I δ := by
  refine Route.comparison hν (fun d h₁ h₂ => ?_) I hd hd'
  obtain ⟨C,hC,h⟩ := Route.finite NonGaussian.Threshold.betaChi_pos h₁ h₂
  exact ⟨C,hC,Route.step hν h₂ h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall
end
