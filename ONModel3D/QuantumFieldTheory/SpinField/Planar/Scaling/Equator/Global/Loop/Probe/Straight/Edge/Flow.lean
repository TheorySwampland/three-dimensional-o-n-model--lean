module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Leakage.Transfer
public import UniqueCFT.Entropy.Inner.Radial.Variation
public import UniqueCFT.Entropy.Loop.Time

/-! Radial motion relative to the common disk and its two signed window bounds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Edge

open Filter Set MeasureTheory Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Inner
open UniqueCFT.Entropy.Sweep.Inner.Polygon
open UniqueCFT.Geometry.Polygon
open Window.Pulse

variable {S : Finset Sweep.Site → ℝ} {n : ℕ} {M w r t x D : ℝ}


def flow (S : Finset Sweep.Site → ℝ) (n : ℕ) (q s : ℝ) :=
  2 * n * (exp s)^2 *
    (∫ θ in Ioo 0 (turn n), radialWeight n θ * (rootMean S (exp s) -
      rootCost S (rounded n (side n q (exp s)) (exp s)) (capPoint (exp s) 0 θ))) -
    sideFactor n * (straightLog S s - pairLog S s)

def Upper (S : Finset Sweep.Site → ℝ) : Prop :=
  ∀ k : ℕ, ∃ (C : ℝ) (n₀ : ℕ), 0 ≤ C ∧ ∀ n : ℕ, n₀ ≤ n →
    ∃ U : ℝ → ℝ, Measurable U ∧ (∀ t, 0 ≤ U t) ∧
      (∀ t k, IntegrableOn (fun s => U (t+s)) (Potential.band k)) ∧
      (∀ t, (∫ s in Potential.band k, U (t+s)) ≤ C * (n:ℝ) ^ (1/4:ℝ)) ∧
      ∀ q s : ℝ, exp s < q → flow S n q s ≤ U s

def Lower (S : Finset Sweep.Site → ℝ) : Prop :=
  ∀ k : ℕ, ∃ (C : ℝ) (n₀ : ℕ), 0 ≤ C ∧ ∀ n : ℕ, n₀ ≤ n →
    ∀ L : ℝ, 0 < L →
    ∃ U : ℝ → ℝ → ℝ, Measurable (Function.uncurry U) ∧ (∀ z s, 0 ≤ U z s) ∧
      (∀ t, ∀ z ∈ Ioo 0 L, -flow S n (exp (t+L)) (t+z) ≤ U z (t+z)) ∧
      ∀ t A δ : ℝ, 1 ≤ A → 0 ≤ δ → Leakage.ArmBound S k t L A δ →
        IntegrableOn (fun p : ℝ × ℝ => U p.1 (t+p.1+p.2)) (Ioo 0 L ×ˢ Potential.band k) ∧
        (∫ z in Ioo 0 L, ∫ s in Potential.band k, U z (t+z+s)) ≤
          C * (A * (n:ℝ) ^ (1/4:ℝ) + δ) * (1+L)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Edge
end
