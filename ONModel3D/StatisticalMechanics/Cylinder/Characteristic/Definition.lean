module

public import ONModel3D.StatisticalMechanics.Cylinder.Mixture.Model
import Mathlib.Tactic

/-! Linear tests on both layers of the full real Fourier reading, with transverse Gaussian variance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Characteristic

open Finset MeasureTheory Filter
open Mehler (Label)
open Reading (Pair Full)
open scoped Topology Matrix InnerProductSpace BoundedContinuousFunction

variable {N : ℕ+} {S : Finset Label} {ρ : ℝ} {r R : ℕ}

def tangent (a : SpinSpace N) : SpinSpace N := Chart.pack (Reading.cut a, 0)

def pair (a x : Pair N) : ℝ := ⟪a.1, x.1⟫_ℝ + ⟪a.2, x.2⟫_ℝ

def pairing (c z : Full N S) : ℝ :=
  ⟪c.1, z.1⟫_ℝ + ∑ k : ↥S, (pair (c.2 k).1 (z.2 k).1 + pair (c.2 k).2 (z.2 k).2)

def test (c z : Full N S) : ℂ := Complex.exp ((pairing c z : ℂ) * Complex.I)

def arc (u v : ℝ) (a b : SpinSpace N) : ℝ :=
  Mehler.variance u v * (‖tangent a‖ ^ 2 + ‖tangent b‖ ^ 2) +
    2 * Mehler.cross u v * ⟪tangent a, tangent b⟫_ℝ

def mode (r R : ℕ) (k : Label) (a b : Pair N) : ℝ :=
  arc (Mehler.half r k.val) (Mehler.half R k.val) a.1 b.1 +
    arc (Mehler.half r k.val) (Mehler.half R k.val) a.2 b.2

def variance (ρ : ℝ) (r R : ℕ) (c : Full N S) : ℝ :=
  ZeroMode.joint ρ r R * ‖tangent c.1‖ ^ 2 +
    ∑ k : ↥S, mode r R k.val (c.2 k).1 (c.2 k).2

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Characteristic
end
