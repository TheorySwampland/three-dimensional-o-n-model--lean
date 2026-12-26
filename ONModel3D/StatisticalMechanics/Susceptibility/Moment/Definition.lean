module

public import ONModel3D.StatisticalMechanics.Susceptibility.Kernel.Moment
public import ONModel3D.StatisticalMechanics.Susceptibility.Common
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis

/-! The radial moment used for the lower estimates before restoring the field normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Moment

open MeasureTheory Filter PhaseDiagram
open PhaseDiagram.Decay.Radial (rad)
open Stiffness.Slab (fieldKernel)
open scoped Topology InnerProductSpace

variable {N : ℕ+} {β h : ℝ} {i j : Fin N}

open QuantumFieldTheory.SpinField.NonGaussian (betaChi)

def radial (T : Site → ℝ) := ∑' x : Site, (rad x : ℝ)^2 * T x

def load (β : ℝ) (i j : Fin N) (h : ℝ) := h^2 * radial (fieldKernel β i j h)

def X (R : ℕ) := boxSum (XY.freeState betaChi) R

def planar (β h : ℝ) := load β (N := 2) 0 1 h

theorem radial_nonneg (hN : 2 ≤ N.val) (hij : i ≠ j) (hβ : 0 < β) (hh : 0 < h) :
    0 ≤ radial (fieldKernel β i j h) :=
  tsum_nonneg fun x => mul_nonneg (sq_nonneg _) (Kernel.nonneg hN hij hβ hh x)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Moment
end
