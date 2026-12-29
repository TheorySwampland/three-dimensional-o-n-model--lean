module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wall.Cut

/-! A cut of bonds near one set changes the marginal on a distant set by a
bounded factor, at every coupling below the critical one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Tube

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.WallGate
open Stress.Fixed.Construction.WallGate.Tube
open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist MeasureTheory NonGaussian Filter
open Angle
open XY.Current (internalBonds)

variable {Ω S U : Finset Site} {D E : Finset LatticeBond} {β C : ℝ}

/-- A single deletion inside U costs the square of the response of U and S
in the full ambient graph. Prior deletions are unrestricted. -/
theorem marginal_upper_lattice [Coupling β] (o : ↥Ω) (h : E ⊆ D) (hD : D ⊆ internalBonds Ω)
    (hU : ∀ e ∈ D \ E, e.1 ∈ U ∧ target e ∈ U) (hd : Disjoint U S)
    (hC : UniformCross Ω U S C) (a : ↥Ω → Circle) :
    marginal (region Ω S) (Tube.weight β o D) a ≤
      Real.exp (2 * C ^ 2) * marginal (region Ω S) (Tube.weight β o E) a :=
  Tube.marginal_upper (region_disjoint hd.symm) (coupling_nonneg (coupling_pos β).le Ω E)
    (coupling_mono (coupling_pos β).le h) (coupling_cut o h hD hU)
    (Infrared.Wall.cross (coupling_pos β).le (coupling_le β) o hd (h.trans hD) hC) a

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Tube
end
