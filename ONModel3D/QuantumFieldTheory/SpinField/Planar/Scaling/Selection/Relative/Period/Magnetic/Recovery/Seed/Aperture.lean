module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Cell

/-! The head slot of a strictly narrower window admits remote exterior tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open MeasureTheory Network Network.Flow Set
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Placement (Layout)
open Flow.Slot (Mass)
open Recovery.Local (Window Margin)
open scoped Topology Classical

variable {κ : Type} {F : Network.Flow.Frame κ} {u q v s b : ℝ} {k n : ℕ}
    {L : Layout F u u k} {S : Set (Point 2)} {a c : Spacing}


structure Clearance (h : Window F q u k S a) : Prop where
  inside : ∀ y, ‖(h.layout y).center 0‖ + ((h.layout y).scale 0).val < u
  apart : ∀ y i, i ≠ 0 → ((h.layout y).scale 0).val + ((h.layout y).scale i).val*q ≤
    ‖(h.layout y).center 0 - (h.layout y).center i‖

theorem clearance (h : Window F q u k S a) (g : Window F q u k S c)
    (ha : a.val < c.val*q) (hz : h.zoom = g.zoom)
    (hc : h.center = g.center) (hs : h.scale = g.scale) : Clearance h := by
  have he : g.zoom.val*a.val < g.zoom.val*c.val*q := by
    rw [mul_assoc]
    exact mul_lt_mul_of_pos_left ha g.zoom.property
  constructor
  · intro y
    have hm := (g.layout y).inside 0
    rw [g.head,g.aperture] at hm
    rw [h.head,h.aperture,hz]
    exact (add_lt_add_right he _).trans_le hm
  intro y i hi
  cases i using Fin.cases with
  | zero => exact (hi rfl).elim
  | succ i =>
    have hm := (g.layout y).apart 0 i.succ (Fin.succ_ne_zero i).symm
    rw [g.head,g.aperture,g.tail,g.fixed] at hm
    rw [h.head,h.aperture,h.tail,h.fixed,hz,hc,hs]
    exact (add_le_add he.le le_rfl).trans hm

structure Aperture (F : Network.Flow.Frame κ) (q v u s b : ℝ) (a : Spacing) : Prop where
  margin : Margin F q v u s a
  grid : ∃ l : ℕ, a.val = (b^l)⁻¹
  wider : ∃ c : Spacing, Margin F q v u s c ∧ a.val < c.val*q

theorem exists_aperture (hq : 0 < q) (h₁ : q < v) (h₂ : v < u)
    (hu : u < 1/2) (hs : 0 < s) (hb : 1 < b) (hp : ∃ p : ℤ, b = F.period^p)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ a : Spacing, a.val < δ ∧ Aperture F q v u s b a := by
  obtain ⟨c,hc⟩ := Local.exists_margin F hq h₁ h₂ hs
  obtain ⟨l,hl⟩ := exists_pow_lt_of_lt_one (lt_min hδ (mul_pos c.property hq))
    (inv_lt_one_of_one_lt₀ hb)
  rw [inv_pow,lt_min_iff] at hl
  have h₀ := zero_lt_one.trans hb
  have hh := hl.2.le.trans (mul_le_of_le_one_right c.property.le
    (show q ≤ 1 by linarith only [h₁,h₂,hu]))
  have hk := mul_le_mul_of_nonneg_right hh hq.le
  refine ⟨⟨_,inv_pos.mpr (pow_pos h₀ l)⟩,hl.1,⟨hq,h₁,h₂,hh.trans hc.small,?_,
    hk.trans hc.boundary,hk.trans hc.gap⟩,⟨l,rfl⟩,c,hc,hl.2⟩
  obtain ⟨p,hp⟩ := hp
  refine ⟨-(p*l),?_⟩
  change (b^l)⁻¹ = _
  rw [hp,zpow_neg,zpow_mul,zpow_natCast]

namespace Aperture

variable (h : Aperture F q v u s b a)

theorem blank : Clearance h.margin.blank.window := by
  obtain ⟨c,hc,ha⟩ := h.wider
  exact clearance _ hc.blank.window ha rfl rfl rfl

theorem core (L : Layout F u u k) (hs : ∀ i, s ≤ (L.scale i).val) :
    Clearance (h.margin.window L hs).window := by
  obtain ⟨c,hc,ha⟩ := h.wider
  exact clearance _ (hc.window L hs).window ha rfl rfl rfl

theorem strip (hu : u < 1/2) (hs : s ≤ 1) {A : Type} (d : Letter.Pattern A) (i : Site) :
    Clearance (h.margin.stripWindow hu hs d i) := by
  obtain ⟨c,hc,ha⟩ := h.wider
  exact clearance _ (hc.stripWindow hu hs d i) ha rfl rfl rfl

end Aperture


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
