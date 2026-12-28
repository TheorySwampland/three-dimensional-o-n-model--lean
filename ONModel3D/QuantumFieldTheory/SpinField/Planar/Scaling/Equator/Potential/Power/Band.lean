module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Power.Geometric
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Power.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Work.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! One radius change compares a general label pair to its two
diagonal endpoints. The first-angle cost is incurred only once
and is independent of the number of bands. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

namespace Power

variable {V W : ℕ → ℝ → ℝ → ℝ} {G : ℕ → ℝ → ℝ}
  {L x y C : ℝ}

private theorem ordered (h : Variation V G W) (ho : ∀ k s, G 0 s ≤ G k s)
    (hw : ∀ k u v, 0 ≤ W k u v) (k : ℕ) (hd : ∀ s, |V k s s| ≤ C)
    (hxy : x ≤ y) (hl : y - x ≤ L) :
    |V k x y| ≤ C + Real.pi / 2 * retreat G L y := by
  have hx : x - y ∈ Icc (-L) 0 := ⟨by linarith only [hl], sub_nonpos.mpr hxy⟩
  have hu := h.first_leg ho hw k hx y 0
  have hv := h.first_leg ho hw k hx y (x-y)
  have he : y + (x-y) = x := by ring
  rw [he, add_zero] at hu
  rw [he, h.symm k y x] at hv
  exact abs_le.mpr ⟨by linarith only [hv, (abs_le.mp (hd x)).1],
    hu.trans (add_le_add (abs_le.mp (hd y)).2 le_rfl)⟩

theorem Linear.band (h : Linear V) (hv : Variation V G W)
    (ho : ∀ k s, G 0 s ≤ G k s) (hw : ∀ k u v, 0 ≤ W k u v) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ k L x y, |x - y| ≤ L →
      |V k x y| ≤ A * ((k : ℝ) + 1) + Real.pi / 2 * retreat G L (max x y) := by
  obtain ⟨A, ha, hd⟩ := h
  refine ⟨A, ha, fun k L x y hl => ?_⟩
  rcases le_total x y with hxy | hyx
  · rw [max_eq_right hxy]
    exact ordered hv ho hw k (hd k) hxy (by linarith only [(abs_le.mp hl).1])
  · rw [max_eq_left hyx, hv.symm k x y]
    exact ordered hv ho hw k (hd k) hyx (abs_le.mp hl).2

variable {M U : ℝ → ℝ → ℝ → ℝ} {B : ℝ} {b : ℕ → ℝ}

/-- The geometric interpolation and the radial estimate need no
pointwise control on a time-dependent density at arbitrary apertures. -/
theorem Linear.growth (h : Linear (M ∘ b)) (hs : Sector M U B)
    (hb : Aperture b B) (hg : Geometric b B) (hv : Variation (M ∘ b) G W)
    (ho : ∀ k s, G 0 s ≤ G k s) (hw : ∀ k u v, 0 ≤ W k u v) (hf : First G) :
    Growth M B := by
  obtain ⟨A, ha, hd⟩ := h.band hv ho hw
  obtain ⟨D, hd₀, hi⟩ := hg.index hb
  intro L hL
  obtain ⟨R, hR⟩ := hf L hL
  refine ⟨A * D, mul_nonneg ha hd₀, fun t => Real.pi / 2 * retreat G L t,
    ⟨Real.pi / 2 * R, hR.mono fun _ hh => mul_le_mul_of_nonneg_left hh
      (half_pos Real.pi_pos).le⟩, ?_⟩
  intro u hu x y hxy
  obtain ⟨k, hk, hu', hn⟩ := hi u hu
  have h₁ := hs.order x y (hb.valid (k+1)) hu hk
  have h₂ := hs.order x y hu (hb.valid k) hu'
  have hl := (abs_le.mp (hd (k+1) L x y hxy)).1
  have hr := (abs_le.mp (hd k L x y hxy)).2
  simp only [Function.comp_apply, Nat.cast_succ] at hl hr
  have hh := mul_le_mul_of_nonneg_left hn ha
  exact abs_le.mpr ⟨by linarith only [hl, h₁, hh], by linarith only [hr, h₂, hh, ha]⟩

end Power

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
