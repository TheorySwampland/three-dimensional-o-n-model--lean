module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Leakage.Definition

/-! # A radial comparison with a variable bound for short arms

The bound on a translated window has two parts. The power of the arm
length is uniform. The additive term may depend on the starting time
and is reduced at each application of the comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Leakage

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.Inner
open Window.Pulse

/-- A logarithmic cost for cutting the angle away from zero. -/
def SlopeBudget (S : Finset Sweep.Site → ℝ) : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ Ioc (0:ℝ) 1, ∀ t : ℝ,
    (∫ s in Potential.band k, slope S a (t+s)) ≤ C * (1 + |log a|)

/-- An arm bound on all translates required by a single polygon. -/
def ArmBound (S : Finset Sweep.Site → ℝ) (k : ℕ) (t L A δ : ℝ) : Prop :=
  ∀ z ∈ Icc (0:ℝ) L, ∀ u ∈ Ioc (0:ℝ) 1,
    (∫ s in Potential.band k, arm S u (t+z+s)) ≤ A * u ^ (-1/4 : ℝ) + δ

/-- The upper radial endpoint uses the current arm bound. Integrating
the singularity at that endpoint costs a quarter power of the number
of sides. The additive term is paid without that power. -/
def Transfer (S : Finset Sweep.Site → ℝ) : Prop :=
  ∀ k : ℕ, ∃ (C : ℝ) (n₀ : ℕ), 0 ≤ C ∧ ∀ n : ℕ, n₀ ≤ n →
    ∀ w ∈ Ioc (0:ℝ) 1, 1000 ≤ (n:ℝ)*w → ∀ t A δ : ℝ, 1 ≤ A → 0 ≤ δ →
      ArmBound S k t (log ((n:ℝ)*w)) A δ →
      (∫ s in Potential.band k, ∫ x in labels, edge S n w (t+s) x) ≤
        C * (A * (n:ℝ) ^ (1/4:ℝ) + δ) * (1+log ((n:ℝ)*w)) / ((n:ℝ)*w)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Leakage
end
