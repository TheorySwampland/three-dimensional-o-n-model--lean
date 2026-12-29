module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Tube.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Tube.Window
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The power form of the thin deletion cost, at every coupling below the
critical one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Tube

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.WallGate
open Stress.Fixed.Construction.WallGate.Tube
open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist MeasureTheory NonGaussian Filter
open scoped Topology

open Angle
open XY.Current (internalBonds)

variable {β : ℝ}

variable {c A γ ε : ℝ} {n w R K : ℕ} {Ω S U Z : Finset Site} {D E : Finset LatticeBond}

private theorem ratio {u v : ℝ} (hc : 0 < c) (hR : 0 < (R : ℝ))
    (hr : c * n ≤ 2 * R) (hv : 0 ≤ v) (hu : u ≤ v * n) :
    22 * u / R ≤ 44 / c * v := by
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hR hc]
  linarith only [mul_le_mul_of_nonneg_right hu hc.le, mul_le_mul_of_nonneg_left hr hv]

private theorem cost_power {N : ℕ} (hc : 0 < c) (hε : 0 < ε) (hγ : 0 < γ) (hw : 1 ≤ w)
    (hw' : (w : ℝ) ≤ γ * n) (hR : 1 ≤ R) (hr : c * n ≤ 2 * R) (hN : N * w ≤ K * n) :
    (N : ℝ) * (2 * (A * ((↑(22 * w : ℕ) : ℝ) / R) ^ (1 / 2 + ε)) ^ 2) ≤
      (88 * A ^ 2 * K / c * (44 / c) ^ (2 * ε)) * γ ^ (2 * ε) := by
  let p := 22 * (w : ℝ) / R
  have hp : 0 < p := by unfold p; positivity
  have hR' : 0 < (R : ℝ) := by positivity
  have h₁ : (N : ℝ) * p ≤ 44 / c * K := by
    rw [show (N : ℝ) * p = 22 * (N * (w : ℝ)) / R by unfold p; ring]
    exact ratio hc hR' hr (Nat.cast_nonneg K) (by exact_mod_cast hN)
  have h₂ : p ^ (2 * ε) ≤ (44 / c * γ) ^ (2 * ε) :=
    Real.rpow_le_rpow hp.le (ratio hc hR' hr hγ.le hw') (by positivity)

  have he : (p ^ (1 / 2 + ε)) ^ 2 = p * p ^ (2 * ε) := by
    rw [← Real.rpow_mul_natCast hp.le, Nat.cast_ofNat,
      show (1 / 2 + ε) * 2 = 1 + 2 * ε by ring, Real.rpow_add hp, Real.rpow_one]
  push_cast
  calc
    _ = 2 * A ^ 2 * (N * p) * p ^ (2 * ε) := by
      change (N : ℝ) * (2 * (A * p ^ (1 / 2 + ε)) ^ 2) = _
      rw [mul_pow, he]
      ring
    _ ≤ 2 * A ^ 2 * (44 / c * K) * (44 / c * γ) ^ (2 * ε) := by gcongr
    _ = _ := by rw [Real.mul_rpow (by positivity) hγ.le]; ring

/-- The covering number cancels the first power of the width-to-distance
ratio. A gain of ε for the pin response yields a gain of 2 ε for deletion. -/
theorem marginal_upper_power [Coupling β] (o : ↥Ω) (h : E ⊆ D) (hD : D ⊆ internalBonds Ω)
    (hU : ∀ e ∈ D \ E, e.1 ∈ U ∧ target e ∈ U)
    (hc : 0 < c) (hε : 0 < ε) (hγ : 0 < γ) (hw : 1 ≤ w) (hw' : (w : ℝ) ≤ γ * n)
    (hR : 1 ≤ R) (hr : c * n ≤ 2 * R) (hN : Z.card * w ≤ K * n)
    (hcov : ∀ x ∈ U, ∃ z ∈ Z, ‖x - z‖ ≤ (10 : ℝ) * w)
    (hs : ∀ x ∈ U, ∀ y ∈ S, (R : ℝ) ≤ ‖x - y‖) (hA : 0 ≤ A)
    (hC : ∀ (z : Site) (B : Finset Site), (∀ x ∈ B, ‖x - z‖ ≤ (↑(22 * w : ℕ) : ℝ)) →
      (∀ y ∈ S, (R : ℝ) ≤ ‖y - z‖) →
        UniformCross Ω B S (A * ((↑(22 * w : ℕ) : ℝ) / R) ^ (1 / 2 + ε)))
    (a : ↥Ω → Circle) :
    marginal (region Ω S) (Tube.weight β o D) a ≤
      Real.exp ((88 * A ^ 2 * K / c * (44 / c) ^ (2 * ε)) * γ ^ (2 * ε)) *
        marginal (region Ω S) (Tube.weight β o E) a :=
  (marginal_upper_window (β := β) o h hD hU hw hcov hR hs (by positivity) hC a).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (cost_power hc hε hγ hw hw' hR hr hN))
      (marginal_pos _ (continuous_graphWeight _ _ _) (graphWeight_pos _ _ _) _).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Tube
end
