module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Tile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Prefix

/-! Only a retained remote endpoint needs the second time
estimate. Its single-leg price cancels from the absorption test. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label

open StatisticalMechanics.PhaseDiagram Decay.Radial
open NonGaussian.Bridge
open Scaling.Thermal.Length.Arrival (four)
open Diagonal (Local)
open Jump (tile total guide guide_pos TwoLabel)
open NonGaussian (betaChi)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {G : NonGaussian.Bridge.Graph I E} {q : I → ℝ} {P : Site → I} {B D : Finset Site}
    {K m b k g f C A ξ U β : ℝ} {z : Site} {t r M s L : ℕ}

theorem retained (h : Local G q D P B K m b) {v : Site}
    (hv : ξ * D.card * guide β z v ≤ total G q P D v) (i : Site) (hi : i ∈ D) :
    ξ / (4 * K) * guide β z v ≤ response G q (P v) (P i) := by
  have he : total G q P D v = ∑ u ∈ D, response G q (P v) (P u) :=
    Finset.sum_congr rfl fun _ _ => response_comm ..
  have hu := (hv.trans_eq he).trans (h.external (h.inside hi) h.inside (P v))
  have hp := h.pos
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ h.card_pos
  linarith only [hu]

theorem two_label (hβ : β ∈ Set.Ioc 0 betaChi) (hξ : 0 < ξ)
    (hq : 0 ≤ q) (hQ : q ≤ 1)
    (hr : 1 ≤ r) (ht : 12*r ≤ t) (hd : r ∣ t) (hu : t ≤ M*r)
    (h : Local G q (tile t z) P B K m b)
    (hc : ∀ c, tile r c ⊆ tile t z → ∃ B', Local G q (tile r c) P B' k g f)
    (hU : 0 < U) (hC : 0 ≤ C) (hA : 0 ≤ A) (y : I)
    (he : ∀ v ∈ box (3*s), L*t ≤ rad (v-z) →
      ξ * (tile t z).card * guide β z v ≤ total G q P (tile t z) v →
      second G q (tile t z) P y (P v) ≤ U * (tile t z).card * b *
        (diagonal G q (tile t z) P y (P v) +
          b / (((tile t z).card:ℝ) * m) * pairs G q (tile t z) P y (P v)))
    (hw : ∀ i ∈ tile t z, ∀ w ∈ tile t z, w-i ∉ box (t/2) →
      response G q (P w) (P i) ≤ C*m)
    (ha : ∀ v ∈ box (3*s), L*t ≤ rad (v-z) →
      ∀ i ∈ tile t z, ∀ w ∈ tile t z, w-i ∉ box (t/2) →
        four G (P v) (P w) (P i) (P i) q ≤ A*b*guide β z v)
    (hs : A*b / (ξ/(4*K)) * ratio k g f * (729+C) ≤ m/2) :
    TwoLabel G q P y (tile t z) β ξ (constant K U M) z s L t := by
  intro v hv hd' hmass
  have hg := guide_pos hβ z v
  have hk := h.pos
  have hb := h.double
  refine two_block hq hQ hr ht hd hu h hc hU hC (by positivity : 0 < ξ/(4*K)*guide β z v)
    (by positivity : 0 ≤ A*b*guide β z v) y (P v)
    (he v hv hd' hmass) (retained h hmass) hw (ha v hv hd') ?_
  rwa [mul_div_mul_right _ _ hg.ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label
