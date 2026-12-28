module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Scale.Rate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Spacing.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The square root of a product of two rotation costs is bounded at
the original lattice radius, with a fixed loss for enlarging the inner cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Scale

open MeasureTheory StatisticalMechanics PhaseDiagram
open NonGaussian.Qualification (amplitude amplitude_pos)
open Plan.Scale (State Growth)
open Relay (tau SecondRate)

variable {ν : State} {α A C H : ℝ} {r k R d : ℕ} {x : Site}

private theorem payment {u v t : ℝ}
    (hu : 0 ≤ u ∧ u ≤ 1/64) (hv : 0 ≤ v ∧ v ≤ 1/64) (h : u ≤ t) (g : v ≤ t) :
    0 ≤ 256 * u * v ∧ 256 * u * v ≤ 1 ∧ Real.sqrt (256 * u * v) ≤ 16 * t := by
  have ht := hu.1.trans h
  have hh := mul_le_mul hu.2 hv.2 hv.1 (by norm_num)
  have hg := mul_le_mul h g hv.1 ht
  refine ⟨mul_nonneg (mul_nonneg (by norm_num) hu.1) hv.1, by linarith only [hh], ?_⟩
  have hs : 256 * u * v ≤ (16 * t)^2 := by linarith only [hg]
  exact (Real.sqrt_le_sqrt hs).trans_eq (Real.sqrt_sq (mul_nonneg (by norm_num) ht))

theorem cost (a : Growth ν α C) (hA : 0 ≤ A) (hH : 0 ≤ H)
    (hr : 1 ≤ r) (hR : r ≤ R) (hk : R ≤ k*r) (hl : R ≤ d)
    (hu : tau (move 0 (box R)) (move 0 (box d)) 1 ≤ 1/8)
    (hv : tau (move x (box R)) (move x (box d)) 1 ≤ 1/8)
    (h : SecondRate ν 0 R d H) (g : SecondRate ν x R d H) :
    let L := 256 * tau (move 0 (box R)) (move 0 (box d)) 2 *
      tau (move x (box R)) (move x (box d)) 2
    0 ≤ L ∧ L ≤ 1 ∧ A * Real.sqrt L ≤
      (A * (16 * H) * (C * (k:ℝ)^2)) * (amplitude ν d / amplitude ν r) := by
  obtain ⟨hp,hq,hw⟩ := payment (t := H * (amplitude ν d / amplitude ν R))
    (second ν hl hu) (second ν hl hv) h g
  have ha := amplitude_pos a.free r
  have hb := amplitude_pos a.free R
  have hd := amplitude_pos a.free d
  have hc : amplitude ν d / amplitude ν R ≤
      C * (k:ℝ)^2 * (amplitude ν d / amplitude ν r) := by
    rw [← mul_div_assoc,div_le_div_iff₀ hb ha]
    exact (mul_le_mul_of_nonneg_left (Spacing.compare_radius a hr hR hk) hd.le).trans_eq
      (by ring)
  refine ⟨hp,hq,(mul_le_mul_of_nonneg_left hw hA).trans ?_⟩
  rw [← mul_assoc (16:ℝ), ← mul_assoc A]
  exact (mul_le_mul_of_nonneg_left hc (mul_nonneg hA
    (mul_nonneg (by norm_num) hH))).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Scale
end
