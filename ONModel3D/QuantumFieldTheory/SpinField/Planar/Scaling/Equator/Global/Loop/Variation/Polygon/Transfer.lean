module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Stair.Dyadic.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Stair.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Stair.Opening
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Polygon.Increment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Wedge.Moment
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

/-! A radial tail estimate for the original corner kernel pays all the
polygon increments up to a single terminal aperture. The diagonal
logarithmic charge then transfers to the transport openings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Polygon

open Set Real
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

open Probe.Straight.Leakage (Logarithmic)

variable {S : Finset Sweep.Site → ℝ} {M D B z C : ℝ}
  {V U : ℝ → ℝ → ℝ → ℝ} {f : ℕ → ℝ → ℝ} {r : ℝ → ℝ}

theorem transfer (hs : StripEntropy S M) (he : ExteriorDecay S) (hd : 0 ≤ D)
    (hh : ∀ q > 0, q^2 * TwoSided.pressure S (Step.halfDisk q) 0 ≤ D)
    (hB : B ∈ Ioc 0 (1/16)) (ht : Stair.Bound S (Stair.dyadic B))
    (hg : Potential.Sector V U B) (hz : exp z ≤ B)
    (hc : 0 ≤ C) (hr : ∀ t, 0 < r t) (hf : ∀ t, |f 0 t| ≤ C)
    (hi : ∀ j t, |f (j+1) t - f j t| ≤
      C * (1 / 2^j + Stair.tail S (Stair.dyadic B j) (r t / 2^j)))
    (hv : ∀ j t, |V (Stair.dyadic B j) t t - f j t| ≤ C) :
    Logarithmic (V ∘ Potential.opening z) := by
  have hb := Stair.dyadic_valid hB.1
  have hπ : B ≤ π/2 := by linarith only [hB.2,pi_gt_three]
  obtain ⟨K,hK,ht'⟩ := ht.tails hs he hb hπ (Wedge.kernel hs he hd hh hπ)
  exact Stair.opening hg hb (Stair.dyadic_geometric hB)
    (increment hc hK hr hf hi ht' hv) hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Polygon
end
