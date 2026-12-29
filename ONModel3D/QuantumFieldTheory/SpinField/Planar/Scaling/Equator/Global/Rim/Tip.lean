module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Tip.Shape
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Area
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Band.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Defer the small triangular corner until the rest of the added wall
has been filled. The two sides share this same local comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim

open Filter MeasureTheory Set
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot Arm.Slot.Step.Jump

namespace Tip

variable {S : Finset Sweep.Site → ℝ} {M r d q t H W : ℝ} {E : Set ℂ}

theorem terminal (hs : StripEntropy S M) (he : ExteriorMonotone S)
    (hr : 0 < r) (hd : d ∈ Ioc (0:ℝ) (1/2)) (hq : 0 < q)
    (hδ : 16*q/d ≤ d/256) (hH : H ∈ Icc (r/3) r) (hW : W ∈ Icc r (5*r))
    (hw : Sweep.Window E) (hx : ∀ z ∈ E, d*r/2 ≤ z.re) :
    charge S E ((wall W t H \ E) ∪ Band.loose r d q t H) (point r d q t H) ≤
      min (G S (d/8*r) (d/8*r/8) (2*q^2*r)) (32 * |M| * q^4*r^2) := by
  have hb := width hr hd hq hδ
  have hg := (window_wall W t H).sdiff hw
  have hj := hg.union (Band.window_loose r d q t H)
  have hy := window_point r d q t H
  refine le_min ?_ ?_
  · have hp := mul_pos hd.1 hr
    have hh : 2*q^2*r ≤ d/8*r := by linarith only [hb,hp]
    let P := Chart.lip (chart t) (d/8*r) (2*q^2*r)
    let B := Chart.low (chart t) (d/8*r)
    let U := Chart.high (chart t) (d/8*r) (2*q^2*r)
    have hclose {z : ℂ} (hz : z ∈ P ∪ U ∪ B) : ‖z‖ < 2*(d/8*r) := by
      rw [← norm t z]
      exact Chart.close hh hz
    have hclear : Disjoint E (P ∪ U ∪ B) := by
      refine disjoint_left.mpr fun z h hz => ?_
      linarith only [hclose hz,hx z h,(le_abs_self _).trans (Complex.abs_re_le_norm z),hp]
    have hP : Disjoint E P := hclear.mono_right (subset_union_left.trans subset_union_left)
    have hs' := inside (H := H) (t := t) hb
    refine Chart.charge_le hs.submod he hs.translate (rigid t) hw hj hy
      (hP.mono_right hs') ?_ hs' hP (hclear.mono_right subset_union_right) ?_ ?_
    · apply disjoint_left.mpr
      rintro z (hz|hz) h
      · exact hz.1.1.not_ge h.1.2.1
      exact h.2 hz
    · apply disjoint_left.mpr
      intro z hz h
      have hl : z.im < t*z.re := hz.elim (fun w => w.1.2.2.2) (fun w => w.1.2.2.2)
      exact ((above t z).mpr hl).not_gt h.2
    intro z hz
    have hz' : z ∈ P ∪ U ∪ B := Or.inl (Or.inr hz)
    rcases local_region hr hd hH hW (hclose hz') ((above t z).mp hz.2) with hw'|hk
    · exact Or.inl ⟨hw',fun h => disjoint_left.mp hclear h hz'⟩
    right
    by_contra h
    exact hz.1.2 (hs' ⟨hk,h⟩)
  rw [charge_symm]
  refine (Area.charge_le hs hy hj hw 0 (show 0 < 2*q^2*r by positivity) ?_).trans_eq
    (by ring)
  intro z hz
  rw [sub_zero]
  exact (size hz).le

end Tip

theorem side {S : Finset Sweep.Site → ℝ} {M : ℝ} (hs : StripEntropy S M) (he : ExteriorMonotone S) : Move.Side S M := by
  intro r d q t H W hr hd hq hδ ht hH hW E hw hx hsign
  have hy := Tip.window_point r d q t H
  have h₁ := Band.slope hs hr hd hq hδ ht hH hW hw hx hsign
  have h₂ := Tip.terminal (t := t) hs he hr hd hq hδ hH hW hw (fun z hz => (hx z hz).1)
  have hf : Band.loose r d q t H ∪ Tip.point r d q t H = Move.extra r d t H :=
    union_sdiff_cancel inter_subset_left
  rw [Move.debit,← hf,chain S hw ((window_wall ..).sdiff hw) (Band.window_loose ..) hy]
  exact add_le_add h₁ h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim
end
