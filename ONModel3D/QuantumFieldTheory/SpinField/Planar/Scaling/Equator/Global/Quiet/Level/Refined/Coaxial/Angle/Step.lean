module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Angle.Marker
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Frame.March
import Mathlib.Tactic.Linarith

/-! A signed angular step is comparable to its tangential displacement, with the same orientation. -/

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

def walk (g : Chart) (r s a b χ : ℝ) := P g r (lead s a b) (angle s a+χ)

theorem Packet.angular_advance (h : Packet E C β θ a b U u s t ε g X Y Q T V M N)
    (hr : r ∈ widths) (hc : χ ∈ Ioc (0:ℝ) (1/10000)) :
    physical θ Q r (walk g r s a b χ) 1 + a ∈ Icc (χ/1000) (1000*χ) :=
  h.view.march h.exact h.large (by linarith only [h.error.2])
    ⟨h.chord.1,by linarith only [h.chord.2]⟩ (h.toDesign.lead_size.trans h.toDesign.sensor.2)
    h.tilt h.move h.wide hr (h.near_width r hr) (φ := angle s a) rfl hc

theorem Packet.retreat (h : Packet E C β θ a b U u s t ε g X Y Q T V M N)
    (hr : r ∈ widths) (hc : -χ ∈ Ioc (0:ℝ) (1/10000)) :
    -(physical θ Q r (walk g r s a b χ) 1 + a) ∈ Icc (-χ/1000) (1000*(-χ)) := by
  have ht := h.view.reverse_march h.exact h.large (by linarith only [h.error.2])
    ⟨h.chord.1,by linarith only [h.chord.2]⟩ (h.toDesign.lead_size.trans h.toDesign.sensor.2)
    h.tilt h.move h.wide hr (h.near_width r hr) (φ := angle s a) rfl hc
  rw [sub_neg_eq_add] at ht
  exact ht

theorem Packet.displacement (h : Packet E C β θ a b U u s t ε g X Y Q T V M N)
    (hr : r ∈ widths) (hc : |χ| ≤ 10^6*a) :
    let e := physical θ Q r (walk g r s a b χ) 1 + a
    |χ| ≤ 1000*|e| ∧ (0 < e → e ≤ 1000*χ) := by
  intro e
  have hu := hc.trans (by linarith only [h.chord.2] : 10^6*a ≤ 1/10000)
  rcases lt_trichotomy χ 0 with hl|he|hl
  · rw [abs_of_neg hl] at hu ⊢
    have ht := h.retreat hr (χ := χ) ⟨neg_pos.mpr hl,hu⟩
    have hs : 0 < -e := lt_of_lt_of_le (by linarith only [hl]) ht.1
    rw [abs_of_neg (neg_pos.mp hs)]
    exact ⟨by linarith only [ht.1],fun hn => False.elim (by linarith only [hs,hn])⟩
  · have hv : e = 0 := by
      dsimp only [e,walk]
      rw [he,add_zero,← show marker g s a b r = P g r (lead s a b) (angle s a) from rfl,
        show physical θ Q r (marker g s a b r) = place a from h.view.point r hr,
        place,triple_one,neg_add_cancel]
    rw [hv,he]; norm_num
  rw [abs_of_pos hl] at hu ⊢
  have ht := h.angular_advance hr ⟨hl,hu⟩
  have hs : 0 < e := lt_of_lt_of_le (by linarith only [hl]) ht.1
  rw [abs_of_pos hs]
  exact ⟨by linarith only [ht.1],fun _ => ht.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial
end
