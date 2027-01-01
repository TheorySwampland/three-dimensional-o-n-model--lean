module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Advance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The unmatched inner rim fits inside the two buffers and the new stage misses the outer cap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial

open Metric Real Set Biarc
open Bow.Fan (Chart Sweep Wide radialSize)
open Latitude (widths belt)
open Stack.Portal (Tight pitch View Exact)
open scoped RealInnerProductSpace


open Stack.Portal (Rigid)
open Refined.Stack (Local stage probe)

variable {a b u U s t θ r w C E β ε : ℝ} {X Y : ℝ → Set ℂ}
    {g : Chart} {Q : ℝ → Rigid} {T V M N : ℝ → ℝ} {x : Space} {z : ℂ}


theorem missed {p m n : ℝ} (hp : p ∈ slopeRange)
    (hm : p+1/1000 ≤ m) (hn : n+1/1000 ≤ p)
    (hh : High a p x) (hl : layer a m x) : ¬layer a n x := by
  intro hr
  have hb : Low a p x := by
    change m * gap a x < x 2 at hl
    change n * gap a x < x 2 at hr
    unfold Low
    rcases le_total (gap a x) 0 with h|h
    · linarith only [hr,h,mul_le_mul_of_nonpos_right hn h,scale_nonneg a x]
    linarith only [hl,h,mul_le_mul_of_nonneg_right hm h,scale_nonneg a x]
  have hd : Band a p x := ⟨hb,hh⟩
  rcases (band_gap hp hd).lt_or_gt with ha|ha
  · exact (band_neg hp hd ha hm hn).2.1 hr
  exact (band_pos hp hd ha hm hn).1 hl

theorem fill_size {m n : ℝ} (hm : n ≤ m) (hn : 1 ≤ n)
    (hl : layer a m x) (hr : ¬layer a n x) (hj : -(a^11) < x 2) :
    size a x ≤ 2*a^11 := by
  unfold layer at hl hr
  have hd : gap a x < 0 := lt_of_not_ge fun h => hr
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right hm h) hl)
  have hs : x 2 ≤ gap a x := (le_of_not_gt hr).trans
    ((mul_le_mul_of_nonpos_right hn hd.le).trans_eq (one_mul _))
  rw [size,abs_of_neg hd,abs_of_neg (hs.trans_lt hd)]
  linarith only [hj,hs]

theorem fill_rim (ha : a ∈ Ioc (0:ℝ) (1/10^60))
    (hx : ‖x‖ = 1) (hs : size a x ≤ 2*a^11) :
    ‖x-near a (-a)‖ < a^8 ∨ ‖x-near a a‖ < a^8 := by
  have he : a ∈ Ioc (0:ℝ) 1 := ⟨ha.1,ha.2.trans (by norm_num)⟩
  obtain ⟨j,hj,hm⟩ := sign_choice ha.1 x
  have hh : ‖x-near a j‖ < a^8 := by
    apply lt_of_mul_lt_mul_left _ ha.1.le
    have hi : a^11 ≤ a^10 := pow_le_pow_of_le_one ha.1.le he.2 (by decide)
    linarith only [tip_distance he hx hj hm,hs,hi,pow_pos ha.1 9,
      mul_le_mul_of_nonneg_left ha.2 (pow_pos ha.1 9).le]
  rcases le_total 0 j with hy|hy
  · rw [abs_of_nonneg hy] at hj
    exact .inr (hj ▸ hh)
  rw [abs_of_nonpos hy] at hj
  exact .inl ((show j = -a by linarith only [hj]) ▸ hh)

namespace Charts

variable (h : Charts E C β θ a b U u s t ε g X Y Q T V M N)
include h


theorem fill (hw : w ∈ widths) (hr : r ∈ Local w)
    (hl : layer a (front a w) (physical θ Q r z))
    (hj : layer a (back a w) (physical θ Q r z) ∨ -(a^11) < physical θ Q r z 2)
    (hz : z ∉ stage g r b U s) :
    ‖physical θ Q r z-near a (-a)‖ < a^8 ∨ ‖physical θ Q r z-near a a‖ < a^8 := by
  obtain ⟨hm,hn⟩ := h.toPacket.outside hw hr
  have hv := missed (h.toPacket.bounded hr.1) hm hn (h.stage_high hr.1 hz) hl
  have hb : 1 ≤ back a w :=
    (h.toPacket.small_chord.slope_bounds
      (Pencil.shifted (d := Pencil.delta) hw (by norm_num [Pencil.delta]))).1
  exact fill_rim h.chord (unit ..) (fill_size (by linarith only [hm,hn] :
    back a w ≤ front a w) hb hl hv (hj.resolve_left hv))

theorem across (hw : w ∈ widths) (hr : r ∈ Local w)
    (hz : z ∈ stage g r b U t \ stage g r b U s) :
    let x := physical θ Q r z
    layer a (front a w) x ∧
      ¬(layer a (back a w) x ∨ (layer a (front a w) x ∧ -(a^11) < x 2)) := by
  have hf : z ∉ Stack.first g r b U := fun he => hz.2 (.inl he)
  obtain ⟨hl,ht⟩ := hz.1.resolve_left hf
  have hd : z ∈ Stack.last g r b U \ Stack.first g r b U := ⟨hl,hf⟩
  have ho := Stack.active (Stack.sites h.move h.wide hr.1) h.active hd
  have hm : s ≤ Stack.bearing g r z := le_of_not_gt fun hh =>
    hz.2 (.inr ⟨hl,(Stack.half_mem ho ⟨h.first,h.mono.trans h.last⟩).mpr hh⟩)
  have hn := (Stack.half_mem ho ⟨h.first.trans h.mono,h.last⟩).mp ht
  obtain ⟨hb,hg,hv⟩ := h.positive_band hr.1 hd ⟨hm,hn.le⟩
  obtain ⟨h₁,h₂⟩ := h.toPacket.outside hw hr
  obtain ⟨h₃,h₄,_⟩ := band_neg (h.toPacket.bounded hr.1) hb hg h₁ h₂
  exact ⟨h₃,not_or.mpr ⟨h₄,fun hh => hv.not_gt hh.2⟩⟩

end Charts

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial
