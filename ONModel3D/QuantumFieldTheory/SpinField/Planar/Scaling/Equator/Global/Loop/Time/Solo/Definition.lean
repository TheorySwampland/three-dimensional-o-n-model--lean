module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Power
public import UniqueCFT.Selection.PotentialFillet
public import UniqueCFT.Selection.Loop.Shift

/-! Straight-arm readings with the weights used in the aperture average.
Here the shoulder opening is half the parameter of the isolated error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Solo

open MeasureTheory Set Real
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

def signal (S : Finset Sweep.Site → ℝ) (f : ℝ → ℝ) (t : ℝ) :=
  ∫ θ in Ioo 0 (π/2), f θ * Inner.fullProfile S (exp t) θ

def q (p ε θ : ℝ) := min ((θ/ε)^p) 1

def cap (p ε θ : ℝ) := min (q p ε θ) (ε/θ)

def far (β θ : ℝ) := if β/64 ≤ θ then β/θ else 0

def near (β θ : ℝ) := if θ ≤ β/2 then θ^(1/12:ℝ) else 0

def retain (β θ : ℝ) := if β/2 < θ then (1:ℝ) else 0

def mask (C p ε θ : ℝ) := q p ε θ - C*(p + ε^(1/12:ℝ))*cap p ε θ

def error (S : Finset Sweep.Site → ℝ) (β t : ℝ) :=
  Shoulder.soloError S (exp t) β

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Solo
end
