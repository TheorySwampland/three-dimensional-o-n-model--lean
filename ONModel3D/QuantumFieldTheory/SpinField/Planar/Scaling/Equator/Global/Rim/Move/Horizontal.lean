module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Move.Widen
import Mathlib.Tactic.Linarith

/-! The test remains at least half a margin from either wall.
The second frame reverses the slope. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Move

open MeasureTheory Set Filter
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm Arm.Slot.Step.Jump
open Arm.Slot (charge charge_eq)

variable {S : Finset Sweep.Site → ℝ} {M r d w q t H : ℝ} {E : Set ℂ}

def tip (S : Finset Sweep.Site → ℝ) (M r d q : ℝ) :=
  min (G S (d/8*r) (d/8*r/8) (2*q^2*r)) (32 * |M| * q^4*r^2)

def shift (S : Finset Sweep.Site → ℝ) (r d q W t H : ℝ) :=
  flank S r q W (t+16*q/d) H - flank S r q W (t-16*q/d) H

theorem left_bound (ht : TranslationInvariant S) (hs : Side S M)
    (p : Scale r d w q t H) (he : Sweep.Window E) (h : Near r d q t E) :
    gain S E (tray ((1-d)*r) ((1-d)*r) t H) - gain S E (tray (4*r) ((1-d)*r) t H) ≤
      shift S r d q (2*((1-d)*r)) t (H-t*((1-d)*r)) + tip S M r d q := by
  let u := (1-d)*r
  have hu : u ∈ Icc (r/2) r := p.half_span
  have hk : Pull S (leftAt u t) := pull_rigid ht (left_rigid u t)
  have h₁ : leftAt u t ⁻¹' tray u u t H = wall (2*u) t (H-t*u) := by
    rw [left_move,two_mul]
  have h₂ (z : ℂ) (hz : leftAt u t z ∈ E) : d*r/2 ≤ z.re ∧ z.re < 2*u ∧
      -(H-t*u) < z.im ∧ |z.im - t*z.re| ≤ 2*q*r := by
    obtain ⟨hx,hy⟩ := h.1 _ hz
    have hm := (p.central h hz).2.1
    change |z.re - u| ≤ u - d*r/2 at hx
    change -H+r/4 < z.im-t*u at hm
    change |z.im-t*u - t*(z.re-u)| ≤ 2*q*r at hy
    rw [show z.im-t*u - t*(z.re-u) = z.im-t*z.re by ring] at hy
    exact ⟨by linarith only [(abs_le.mp hx).1],by linarith only [(abs_le.mp hx).2,p.gap],
      by linarith only [hm,p.radius],hy⟩
  rw [hk.change he (window_tray ..) (window_tray ..) (window_wall ..)
    (Band.window_extra ..) h₁ (left_added p)
    (disjoint_left.mpr fun z hz ha => by linarith only [(h₂ z hz).1,ha.2.1,p.gap])]
  refine hs p.radius p.margin p.height p.shift p.tilt p.depth_shift.1
    ⟨by linarith only [hu.1],by linarith only [hu.2,p.radius]⟩ (hk.bounded he) h₂ ?_
  rcases h.2 with h' | h'
  · left
    intro z hz
    have hm : t*(z.re-u) ≤ z.im-t*u := h' _ hz
    linarith only [hm]
  right
  intro z hz
  have hm : z.im-t*u < t*(z.re-u) := h' _ hz
  linarith only [hm]

theorem right_bound (ht : TranslationInvariant S) (hf : Inner.FlipInvariant S) (hs : Side S M)
    (p : Scale r d w q t H) (he : Sweep.Window E) (h : Near r d q t E) :
    gain S E (tray (4*r) ((1-d)*r) t H) - gain S E (tray (4*r) (4*r) t H) ≤
      shift S r d q (4*r+(1-d)*r) (-t) (H+t*((1-d)*r)) + tip S M r d q := by
  let u := (1-d)*r
  have hu : u ∈ Icc (r/2) r := p.half_span
  have hk := reverse_pull ht hf u t
  have h₂ (z : ℂ) (hz : rightAt u t z ∈ E) : d*r/2 ≤ z.re ∧ z.re < 4*r+u ∧
      -(H+t*u) < z.im ∧ |z.im - -t*z.re| ≤ 2*q*r := by
    obtain ⟨hx,hy⟩ := h.1 _ hz
    have hm := (p.central h hz).2.1
    change |u-z.re| ≤ u - d*r/2 at hx
    change -H+r/4 < z.im+t*u at hm
    change |z.im+t*u - t*(u-z.re)| ≤ 2*q*r at hy
    rw [show z.im+t*u - t*(u-z.re) = z.im - -t*z.re by ring] at hy
    exact ⟨by linarith only [(abs_le.mp hx).2],by linarith only [(abs_le.mp hx).1,p.gap,p.radius,hu.2],
      by linarith only [hm,p.radius],hy⟩
  rw [hk.change he (window_tray ..) (window_tray ..) (window_wall ..)
    (Band.window_extra ..) (right_move ..) (right_added p)
    (disjoint_left.mpr fun z hz ha => by linarith only [(h₂ z hz).1,ha.2.1,p.gap])]
  refine hs p.radius p.margin p.height p.shift (by rw [abs_neg]; exact p.tilt) p.depth_shift.2
    ⟨by linarith only [hu.1,p.radius],by linarith only [hu.2]⟩ (hk.bounded he) h₂ ?_
  rcases h.2 with h' | h'
  · left
    intro z hz
    have hm : t*(u-z.re) ≤ z.im+t*u := h' _ hz
    linarith only [hm]
  right
  intro z hz
  have hm : z.im+t*u < t*(u-z.re) := h' _ hz
  linarith only [hm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Move
end
