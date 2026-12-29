module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Leakage.Definition

/-! # A comparison of cumulative shoulder costs with a trial slope bound

The offset in the trial bound is free. Its choice allows accounting for
the first finitely many angular cuts without a uniform estimate on the
uncut contact rate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Leakage

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.Inner
open Window.Pulse

def Block (S : Finset Sweep.Site → ℝ) (b : ℕ → ℝ) (U : ℕ → ℝ → ℝ) : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (N : ℕ), 1 ≤ N → ∀ R : ℝ, 0 ≤ R →
    (∀ i : ℕ, (∫ s in Potential.band k, slope S (b i/2) (t+s)) ≤ R * ((N:ℝ)+i)) →
    ∀ m : ℕ, N ≤ m →
      (∑ j ∈ Finset.range m, ∫ s in Potential.band k, U j (t+s)) ≤
        C * (1 + R * ((m:ℝ)+1))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Leakage
end
