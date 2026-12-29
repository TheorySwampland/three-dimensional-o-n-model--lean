module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Route.Definition
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Route.Lattice
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Exchange.Local
import Mathlib.Tactic.Linarith

/-!
The lattice edge estimate also permits arbitrary finite charge words
on both sides. Ginibre positivity applies to the same pair of words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Route

open StatisticalMechanics StatisticalMechanics.PhaseDiagram XY
open Thermal Thermal.Heat Thermal.Bond.Single.Germ
open NonGaussian (betaChi)
open NonGaussian.Bridge.Arm (readCharge freeState_ginibre)

variable {ν : Bond.State} {δ C : ℝ}

def WordStep (ν : Bond.State) (δ C : ℝ) : Prop :=
  ∀ (p r : Charge Site) (e : LatticeBond),
    let w := readCharge ν
    let s := evaluation e.1 / evaluation (target e)
    let b := C * ((mark w p r)^(1-δ) + (mark w p s)^(1-δ))
    mark w p (r*s) ≤ b ∧ mark w p (r/s) ≤ b

theorem wordStep (hν : IsFreeBoundaryState betaChi ν) (hd : δ < 1) (h : FiniteStep betaChi δ C) :
    WordStep ν δ C := by
  rw [free_unique hν NonGaussian.Threshold.free_at_chi]
  exact edge_step hd h

theorem mark_nonneg (hν : IsFreeBoundaryState betaChi ν) (p r : Charge Site) :
    0 ≤ mark (readCharge ν) p r := by
  rw [free_unique hν NonGaussian.Threshold.free_at_chi,mark]
  linarith only [freeState_ginibre NonGaussian.Threshold.betaChi_pos.le
    (NonGaussian.Dipole.local_charge p) (NonGaussian.Dipole.local_charge r)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Route
