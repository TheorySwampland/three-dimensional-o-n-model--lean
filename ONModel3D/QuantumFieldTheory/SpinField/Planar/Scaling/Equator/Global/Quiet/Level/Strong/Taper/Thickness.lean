module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Taper.Shoulder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Taper.Bar
import Mathlib.Tactic.Linarith

/-! The two wedges on opposite sides of the chord lie on
opposite sides of its endpoint abscissas. Any opening between
the arcs stays flat close to the endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Taper

open Real Set Metric
open Strong.Chord
open Hinge (wall)
open scoped ENNReal

variable {p s b t r v e a : ℝ} {z : ℂ}


theorem height_bound (hp : p ∈ Chord.small) (hz : z ∈ wall (Chord.cap p)) :
    ‖z‖ ≤ p ∧ |z.im| ≤ 16*p*(p-|z.re|) := by
  have hpos : 0 < Chord.value p 12 z := hz.1.2
  have hneg : Chord.value p (-12) z ≤ 0 :=
    le_of_not_gt fun h => hz.2 (subset_closure ⟨hz.1.1,h⟩)
  have hr : ‖z‖ ≤ p := le_of_not_gt fun h =>
    hpos.not_ge ((far_mono hp left_angle right_angle (by norm_num) h.le).trans hneg)
  have hs := (abs_le.mp (slope_le hp right_angle)).2
  have ht : p^2-‖z‖^2 ≤ 2*p*(p-|z.re|) := by
    linarith only [sq_nonneg (p-‖z‖),mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm z) hp.1.le]
  have hu := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg z) hr 2))
  rw [Chord.value,slope_neg] at hneg
  rw [Chord.value] at hpos
  exact ⟨hr,abs_le.mpr ⟨by linarith only [hneg,hu,ht],by linarith only [hpos,hu,ht]⟩⟩

theorem outer_bound (hp : p ∈ Chord.small)
    (hz : z ∈ Chord.cap p (-12) \ closure (Chord.cap p 12)) : p ≤ |z.re| := by
  have hneg : 0 < Chord.value p (-12) z := hz.1.2
  have hpos : Chord.value p 12 z ≤ 0 :=
    le_of_not_gt fun h => hz.2 (subset_closure ⟨hz.1.1,h⟩)
  have hr : p ≤ ‖z‖ := le_of_not_gt fun h =>
    hneg.not_ge ((near_mono hp left_angle right_angle (by norm_num) h.le).trans hpos)
  have hs := (abs_le.mp (slope_le hp right_angle)).2
  have ht : ‖z‖+p ≤ 1/8 := by linarith only [short hp,domain_norm hz.1.1]
  have hl := mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hr)
  have hu := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr (pow_le_pow_left₀ hp.1.le hr 2))
  rw [Chord.value,slope_neg] at hneg
  rw [Chord.value] at hpos
  have hy : |z.im| ≤ ‖z‖-p :=
    abs_le.mpr ⟨by linarith only [hpos,hu,hl],by linarith only [hneg,hu,hl]⟩
  linarith only [hy,Complex.norm_le_abs_re_add_abs_im z]

theorem shown_flat {c : ℂ} {u : ℝ} (h : Site p c s) (hz : z ∈ frontier (shown p u a r))
    (hc : dist z c < 18*s) : |(Edge.coord c 1 z).im| ≤ s := by
  have hd : dist z c ≤ 24*s := by linarith only [hc,h.pos]
  have hl := h.inside hd
  have ht : |(-1:ℝ)| = 1 := by norm_num
  rw [real_im h.real]
  apply abs_le.mpr
  constructor
  · refine le_of_not_gt fun hy => hz.2 ?_
    rw [(shown_open _ _ _ _).interior_eq]
    have hp := h.outer abs_one hd (by linarith only [hy]) h.zero_shift
    rw [add_zero] at hp
    exact ⟨(upper_mem h.size hl).mpr (h.inner ht hd (by linarith only [hy])),
      .inl ((lower_mem h.size hl).mpr hp)⟩
  have hp : closure (shown p u a r) ⊆ closedBall (pole p (-1)) (span p) := by
    refine closure_minimal (fun z hz => mem_closedBall.mpr ?_) isClosed_closedBall
    exact ((upper_mem h.size hz.1.1).mp hz.1).le
  refine le_of_not_gt fun h' => ?_
  have hj := h.outer ht hd (by linarith only [h']) h.zero_shift
  rw [add_zero] at hj
  exact hj.not_ge (mem_closedBall.mp (hp hz.1))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Taper
end
