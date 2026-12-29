module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Leakage.Initial
import Mathlib.Tactic.Linarith

/-! # Two terms in the uniformization of the arm estimate

The same function of the center is used at all lengths. A gain on the
discarded angular part permits halving its coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Leakage

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.Inner
open Window.Pulse

def Control (S : Finset Sweep.Site → ℝ) (k : ℕ) (H : ℝ → ℝ) (A d : ℝ) : Prop :=
  ∀ t : ℝ, ∀ u ∈ Ioc (0:ℝ) 1, (∫ s in Potential.band k, arm S u (t+s)) ≤
    A * u ^ (-1/4:ℝ) + d * H t

def Gain (S : Finset Sweep.Site → ℝ) (b : ℕ → ℝ) (k : ℕ) : Prop :=
  ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ j in atTop, ∀ (H : ℝ → ℝ) (A d : ℝ),
    Initial S k H → 1 ≤ A → 0 ≤ d → Control S k H A d → ∀ t,
      (∫ s in Potential.band k, loss S (b j/2) (length (b j)) (t+s)) ≤
        A*D*(b j)^(1/32:ℝ) + d * H t / 2

variable {S : Finset Sweep.Site → ℝ} {M A d : ℝ} {k : ℕ} {H : ℝ → ℝ}

theorem Initial.control (h : Initial S k H) (hA : 0 ≤ A) : Control S k H A 1 := by
  intro t u hu
  rw [one_mul]
  exact (h.arm t u hu.1).trans (le_add_of_nonneg_left
    (mul_nonneg hA (rpow_nonneg hu.1.le _)))

theorem Control.translated (h : Control S k H A d) (hi : Initial S k H)
    (hd : 0 ≤ d) (t L : ℝ) : ArmBound S k t L A (d * H t * (1+L)) := by
  intro z hz u hu
  refine (h (t+z) u hu).trans (add_le_add le_rfl ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((hi.shift t z hz.1).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hz.2) (hi.nonneg _))) hd

theorem loss_le_arm (hs : StripEntropy S M) {a u : ℝ} (ha : 0 ≤ a) (hu : 0 < u)
    (t : ℝ) : loss S a u t ≤ arm S u t := by
  rw [← split hs ha hu.le]
  exact le_add_of_nonneg_left (div_nonneg ((front_law hs ha t).limit_nonneg hu.le) hu.le)

theorem Control.loss (h : Control S k H A d) (hs : StripEntropy S M)
    (t : ℝ) {a u : ℝ} (ha : 0 ≤ a) (hu : u ∈ Ioc (0:ℝ) 1) :
    (∫ s in Potential.band k, Straight.loss S a u (t+s)) ≤
      A * u ^ (-1/4:ℝ) + d * H t :=
  (integral_mono (loss_integrable hs ha hu.1 t k) (arm_integrable hs hu.1 t k)
    (fun s => loss_le_arm hs ha hu.1 (t+s))).trans (h t u hu)

theorem arm_window (hs : StripEntropy S M) {a v u : ℝ}
    (ha : 0 ≤ a) (hv : 0 < v) (hvu : v ≤ u) (t : ℝ) (k : ℕ) :
    (∫ s in Potential.band k, arm S u (t+s)) ≤
      (∫ s in Potential.band k, slope S a (t+s)) +
      ∫ s in Potential.band k, loss S a v (t+s) := by
  have hi := slope_integrable hs ha t k
  have hj := loss_integrable hs ha hv t k
  rw [← integral_add' hi hj]
  exact integral_mono (arm_integrable hs (hv.trans_le hvu) t k) (hi.add hj)
    (fun s => (arm_anti hs hv hvu (t+s)).trans (secant_le hs ha hv (t+s)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Leakage
end
