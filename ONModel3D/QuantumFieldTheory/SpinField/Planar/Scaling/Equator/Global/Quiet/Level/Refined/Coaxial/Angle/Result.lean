module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Angle.Pin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Angle.Head
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Angle.Tail
import Mathlib.Tactic.Linarith

/-! Locate the active arc and identify the two exact support discs near the chord endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial

open Metric Real Set Biarc
open Bow.Fan (Chart Sweep Wide radialSize)
open Latitude (widths belt)
open Refined.Stack
open Stack.Portal (place Rigid)
open scoped RealInnerProductSpace

variable {E C β θ a b U u s t ε r χ : ℝ} {g : Chart} {X Y : ℝ → Set ℂ}
    {Q : ℝ → Rigid} {T V M N : ℝ → ℝ} {z : ℂ}

theorem Packet.left (h : Packet E C β θ a b U u s t ε g X Y Q T V M N)
    (hr : r ∈ widths) (hd : ‖physical θ Q r z - near a (-a)‖ < a/10^30) :
    z ∉ probe g r b U ∧ (z ∈ stage g r b U s ↔ z ∈ K g r (lead s a b)) := by
  have v := sites h.move h.wide hr
  by_cases hz : Phase.inBand g r b z
  · obtain ⟨χ,_,h₀,h₁,h₂,h₃,_⟩ := h.pin hr hz
      (show |-a| = a by rw [abs_neg,abs_of_pos h.chord.1]) hd
    exact h.toDesign.left_sign v (h₃ rfl) h₀ h₁ h₂
  exact outside_band v h.active h.lower hz h.toDesign.lead_size s

theorem Packet.right (h : Packet E C β θ a b U u s t ε g X Y Q T V M N)
    (hr : r ∈ widths) (hd : ‖physical θ Q r z - near a a‖ < a/10^30) :
    z ∉ probe g r b U ∧ (z ∈ stage g r b U s ↔ z ∈ K g r (trail t a b)) := by
  have v := sites h.move h.wide hr
  by_cases hz : Phase.inBand g r b z
  · obtain ⟨χ,hχ,h₀,h₁,h₂,_,h₃⟩ := h.pin hr hz (abs_of_pos h.chord.1) hd
    exact h.toDesign.right_sign v ⟨h₃ rfl,(abs_le.mp hχ).2⟩ h₀ h₁ h₂
  exact outside_band v h.active h.lower hz h.toDesign.trail_size s

theorem Packet.positive (h : Packet E C β θ a b U u s t ε g X Y Q T V M N)
    (hr : r ∈ widths) (hz : z ∈ Stack.last g r b U \ Stack.first g r b U)
    (hb : bearing g r z ∈ Icc s t) :
    let x := physical θ Q r z
    x 1 ∈ Icc (-a+a/10^11) (a-a/10^11) ∧ ‖x-place a‖ ≤ a/10 := by
  intro x
  have v := sites h.move h.wide hr
  let χ := bearing g r z - angle s a
  have hc : χ ∈ Icc (a/10^6) (2*a/10^6) := by
    unfold χ angle
    constructor <;> linarith only [h.chord.1,hb.1,hb.2,h.narrow]
  have hh : χ ∈ Ioc (0:ℝ) (1/10000) :=
    ⟨by linarith only [h.chord.1,hc.1],by linarith only [h.chord.2,hc.2]⟩
  let y := walk g r s a b χ
  have hd : dist z y ≤ 10*b := by
    rw [show y = P g r (lead s a b) (bearing g r z) by unfold y walk χ; rw [add_sub_cancel]]
    exact Phase.direct v h.toDesign.sensor h.toDesign.lead_size (band_of_active v h.active hz)
  have h₀ : ‖x - physical θ Q r y‖ ≤ 30*b := (h.forward hr z y).trans
    (by linarith only [hd])
  have h₁ := h.angular_advance hr hh
  have h₂ := abs_le.mp ((component x (physical θ Q r y)).trans h₀)
  constructor
  · change physical θ Q r y 1 + a ∈ Icc (χ/1000) (1000*χ) at h₁
    constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h.chord.1,h.thin,hc.1,hc.2]
  have hp : dist y (marker g s a b r) ≤ χ := by
    rw [dist_eq_norm]
    refine (Stack.Portal.arc_length v.pos v.start (angle s a) χ (lead s a b)).trans ?_
    rw [abs_of_pos hh.1]
    have hu := (Phase.size_range v (lead s a b)).2
    exact mul_le_of_le_one_left hh.1.le (hu.trans
      (by linarith only [h.toDesign.lead_size,h.toDesign.sensor.2,v.size.2]))
  have hv := h.forward hr y (marker g s a b r)
  rw [show physical θ Q r (marker g s a b r) = place a from h.view.point r hr] at hv
  refine (norm_sub_le_norm_sub_add_norm_sub _ (physical θ Q r y) _).trans ?_
  linarith only [h₀,hv,hp,hc.2,h.thin,h.chord.1]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial
end
