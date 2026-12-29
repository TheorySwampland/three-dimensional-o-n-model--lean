module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Leakage.Logarithmic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Power.Geometric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A logarithmic bound in the polygon index remains logarithmic
on the prescribed sequence of transport apertures. Only order of
the sector means is used between the neighboring grid points. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Stair

open MeasureTheory Real Set
open Probe.Straight.Leakage (Logarithmic)

variable {M U : ℝ → ℝ → ℝ → ℝ} {b : ℕ → ℝ} {B z : ℝ}

theorem opening (hs : Potential.Sector M U B) (hb : Potential.Aperture b B)
    (hg : Potential.Power.Geometric b B) (hl : Logarithmic (M ∘ b)) (hz : exp z ≤ B) :
    Logarithmic (M ∘ Potential.opening z) := by
  obtain ⟨A, ha, hv⟩ := hl
  obtain ⟨D, hd, hi⟩ := hg.index hb
  let C := (1+D)*(17+|z|)
  have hc : 0 < C := by unfold C; positivity
  refine ⟨A * (1+|log C|), by positivity, ?_⟩
  intro j t
  have hu := (Potential.opening_valid hz).valid j
  obtain ⟨k, hk, hk', hkn⟩ := hi _ hu
  have hmeas : |M (Potential.opening z j) t t| ≤ A * (1 + log ((k:ℝ)+2)) := by
    have h₁ := hs.order t t (hb.valid (k+1)) hu hk
    have h₂ := hs.order t t hu (hb.valid k) hk'
    have h₃ := (abs_le.mp (hv k t)).2
    have h₄ := (abs_le.mp (hv (k+1) t)).1
    simp only [Function.comp_apply, Nat.cast_succ, show (k:ℝ)+1+1 = k+2 by ring] at h₃ h₄
    have hh := log_le_log (by positivity : 0 < (k:ℝ)+1)
      (show (k:ℝ)+1 ≤ k+2 by linarith)
    exact abs_le.mpr ⟨h₄.trans h₁, (h₂.trans h₃).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hh) ha)⟩
  have hj : 1 + |log (Potential.opening z j)| ≤ (17 + |z|) * ((j:ℝ)+1) := by
    rw [Potential.opening, log_exp, Window.aperture]
    have hq := abs_sub z (16 * (j:ℝ))
    rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ 16*j)] at hq
    linarith only [hq, mul_nonneg (abs_nonneg z) (Nat.cast_nonneg j : (0:ℝ) ≤ j),
      (Nat.cast_nonneg j : (0:ℝ) ≤ j), abs_nonneg z]
  have hindex : (k:ℝ)+2 ≤ C * ((j:ℝ)+1) := by
    unfold C
    rw [mul_assoc]
    exact hkn.trans (mul_le_mul (le_add_of_nonneg_left zero_le_one) hj
      (by positivity) (by positivity))
  have hlog := log_le_log (by positivity : 0 < (k:ℝ)+2) hindex
  rw [log_mul hc.ne' (by positivity)] at hlog
  rw [mul_assoc A]
  refine hmeas.trans (mul_le_mul_of_nonneg_left ?_ ha)
  linarith only [hlog, le_abs_self (log C), mul_nonneg (abs_nonneg (log C))
    (log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) j)))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Stair
