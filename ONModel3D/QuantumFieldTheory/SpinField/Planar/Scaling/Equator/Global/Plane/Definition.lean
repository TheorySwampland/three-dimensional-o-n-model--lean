module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Definition
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.FreeVolume
public import UniqueCFT.Entropy.SweepCell
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Function.Floor

/-! Encode the actual zero-time angles from the free cube and the
infinite spin law on one countable coordinate set. The angular interval
is half open and the first digit has index zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy
open StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)

abbrev Bit := Sweep.Site × ℕ

def place (x : Sweep.Site) : Site := ![0, x 0, x 1]

def layer (n : ℕ) : Finset Sweep.Site :=
  Fintype.piFinset fun _ => Finset.Icc (-(n:ℤ)) n

def sample (n : ℕ) : ProbabilityMeasure (SpinConfiguration 2) :=
  XY.freeLaw betaChi (box n)

def coordinate (z : Spin 2) : ℝ := (π - Complex.arg (XY.point z : ℂ)) / (2*π)

def digit (k : ℕ) (z : Spin 2) : Bool :=
  decide (⌊(2:ℝ)^(k+1) * coordinate z⌋₊ % 2 = 1)

def word (σ : SpinConfiguration 2) (i : Bit) := digit i.2 (σ (place i.1))

theorem measurable_coordinate : Measurable coordinate :=
  (measurable_const.sub (Complex.measurable_arg.comp
    (Circle.measurable_coe.comp XY.point.continuous.measurable))).div_const _

theorem measurable_digit (k : ℕ) : Measurable (digit k) :=
  (measurable_of_countable (fun n : ℕ => decide (n % 2 = 1))).comp
    (measurable_coordinate.const_mul _).nat_floor

theorem measurable_word : Measurable word :=
  Measurable.of_eval fun i => (measurable_digit i.2).comp (measurable_pi_apply (place i.1))

def data (ν : ProbabilityMeasure (SpinConfiguration 2)) : ProbabilityMeasure (Bit → Bool) :=
  ν.map word

def block (k : ℕ) (A : Finset Sweep.Site) := A ×ˢ Finset.range k

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane
end
