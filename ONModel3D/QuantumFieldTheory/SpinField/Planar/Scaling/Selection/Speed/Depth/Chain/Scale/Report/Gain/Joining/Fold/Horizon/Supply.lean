module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Horizon.Panel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform time, space and decay estimates on every moving center.
The exponent and the polynomial losses are chosen after the horizon. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Horizon

open Filter Asymptotics Real
open Meet (PositiveScale window)
open Meet.Weight (actual)
open Integrability (cap shorten)
open scoped Topology Classical

variable {w J a : ℕ → ℝ} {R S : ℕ → ℕ} {g l : Filter ℕ}
    {H B P : ℕ} {C c : ℝ}

open Shift.Scale (Bounded Rapid panel radius)

namespace Wide

variable (h : Wide g l w J a R S)
include h

theorem supply (H : ℕ) (hB : 1 ≤ B) (hP : 1 ≤ P) (D : ℕ) (Z : ℝ) :
    ∀ᶠ s in l, ∀ i : ℤ, (i.natAbs:ℝ) ≤ H*window a s →
      D ≤ span R a B s i ∧ Z * window a s ≤ span R a B s i ∧
      span R a B s i ≤ outer a B P s ∧ outer a B P s ≤ S (move i s) := by
  filter_upwards [h.long H hB D,h.long H hB Z,h.active.large,
    h.bounded_fit (outer_bound h.active B P) H] with s hd hs hu he i hi
  have hp := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) D) hu
  exact ⟨Nat.cast_le.mp (hp.trans (hd i hi)),hs i hi,(min_le_right ..).trans (panel_le hP ..),he i hi⟩

theorem small_span (hB : 1 ≤ B) {i : ℕ → ℤ}
    (hi : ∀ᶠ s in l, ((i s).natAbs:ℝ) ≤ H*window a s) :
    window a =o[l] fun s => (span R a B s (i s):ℝ) := by
  refine isLittleO_iff.mpr fun δ hδ => ?_
  filter_upwards [hi,h.long H hB δ⁻¹,h.active.large] with s he hh hs
  rw [Real.norm_of_nonneg (zero_le_one.trans hs),Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact (inv_mul_le_iff₀ hδ).mp (hh _ he)

theorem rapid (H : ℕ) (hB : 1 ≤ B) (hc : 0 < c)
    {F : ℕ → ℝ} (hF : Bounded l a F) (Z : ℝ) :
    ∀ᶠ s in l, ∀ i : ℤ, (i.natAbs:ℝ) ≤ H*window a s →
      F s * exp (-(c*span R a B s i)) ≤ exp (-(Z*window a s)) := by
  obtain ⟨D,_,hd⟩ := hF
  filter_upwards [hd,h.long H hB ((Z+D)/c)] with s hs ht i hi
  refine (mul_le_mul_of_nonneg_right hs.2 (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  have hu := ht i hi
  rw [div_mul_eq_mul_div,div_le_iff₀ hc] at hu
  linarith only [hu]

theorem pay (H : ℕ) (hB : 1 ≤ B) (P : ℕ) (hC : 0 ≤ C) (hc : 0 < c) (d p : ℕ) :
    ∀ᶠ s in l, ∀ i : ℤ, (i.natAbs:ℝ) ≤ H*window a s →
      C * (1+(outer a B P s:ℝ))^d * exp (-(c*span R a B s i)) ≤ a s^p := by
  have ht := (Shift.Scale.constant h.active zero_le_one).add (outer_bound h.active B P) h.active
  have hf := (Shift.Scale.constant h.active hC).mul (ht.pow d)
  filter_upwards [h.rapid H hB hc hf p,h.active.pos] with s hs hp i hi
  exact (hs i hi).trans (Lattice.accuracy hp p)

end Wide

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Horizon
end
