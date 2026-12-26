module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Probe.Result
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Short.Result

/-! At radii where the loss has not grown faster than a fixed small
slope on any preceding interval, ordinary records control the time
unit of a marked path. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth

open Filter MeasureTheory NonGaussian
open NonGaussian.Budget NonGaussian.Bridge NonGaussian.Threshold
open NonGaussian.Height NonGaussian.Height.Crossing NonGaussian.Height.Experiment

namespace History

def Slow (v : ℕ → ℝ) (τ : ℝ) (j : ℕ) : Prop :=
  ∀ i ≤ j, v j - v i ≤ τ * ((j : ℝ) - i)

def short (ν : State) (j : ℕ) := Slow (saved ν (23/8)) (1/8) j

end History
namespace Slice

open History

def Bound (ν : State) (M V k₀ : ℕ) (c K A : ℝ) : Prop :=
  ∀ {Λ : Finset Site} {N L D k J : ℕ} {η δ r : ℝ} {l : List Segment} {a : ↥Λ},
    Admissible (dyadicLog (boxSum ν)) η k₀ k J N l →
    0 < k → 1/2 ≤ r → 0 ≤ δ → δ + 1/(k₀:ℝ)^2 ≤ 1/1000000 →
    Local.Room Λ L N M → K+2 ≤ D → a.val = -pole D (2^N) →
    let H := retained law a L (2^N) r K A δ k₀ k l
    ∀ (i : ℕ) (hi : i < l.length), V ≤ l[i].v → short ν l[i].v → l[i].long = false →
      H (i+1) ≤ ENNReal.ofReal ((2:ℝ)^(-c)) * H i

end Slice
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth
end
