module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Shoulder
public import UniqueCFT.Entropy.Inner.Polygon.Cost
public import UniqueCFT.Geometry.Crown.SweepScale

/-! # Two uniform prices for the common circular arc of a rounded polygon -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Leakage

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.Inner
open UniqueCFT.Entropy.Sweep.Inner.Saturation (armSecant)
open UniqueCFT.Entropy.Sweep.Inner.Polygon
open UniqueCFT.Geometry.Polygon
open Window.Pulse
open Front (mask mask_valid)

def labels := Icc (1/16:ℝ) (1/12)

def extent (n : ℕ) (w t x : ℝ) :=
  side n (UniqueCFT.Geometry.Polygon.radius n w x (exp t)) (exp t)

def body (n : ℕ) (w t x : ℝ) := rounded n (extent n w t x) (exp t)

def edge (S : Finset Sweep.Site → ℝ) (n : ℕ) (w t x : ℝ) :=
  edgeCost S (exp t) (body n w t x) (UniqueCFT.Geometry.Crown.cut n)

def seam (S : Finset Sweep.Site → ℝ) (n : ℕ) (w t x : ℝ) :=
  seamCost S (exp t) (extent n w t x) (body n w t x) (UniqueCFT.Geometry.Crown.cut n)

def EdgeBudget (S : Finset Sweep.Site → ℝ) : Prop :=
  ∀ k : ℕ, ∃ (C : ℝ) (n₀ : ℕ), 0 ≤ C ∧ ∀ n : ℕ, n₀ ≤ n →
    ∀ w ∈ Ioc (0:ℝ) 1, 1000 ≤ (n:ℝ)*w → ∀ t : ℝ,
      (∫ s in Potential.band k, ∫ x in labels, edge S n w (t+s) x) ≤
        C / Real.sqrt ((n:ℝ)*w)

def SeamBudget (S : Finset Sweep.Site → ℝ) : Prop :=
  ∀ k : ℕ, ∃ (C : ℝ) (n₀ : ℕ), 0 ≤ C ∧ ∀ n : ℕ, n₀ ≤ n →
    ∀ w ∈ Ioc (0:ℝ) 1, 1000 ≤ (n:ℝ)*w → ∀ t : ℝ,
      (∫ s in Potential.band k, ∫ x in labels, seam S n w (t+s) x) ≤
        C * (n:ℝ)^4

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Leakage
end
