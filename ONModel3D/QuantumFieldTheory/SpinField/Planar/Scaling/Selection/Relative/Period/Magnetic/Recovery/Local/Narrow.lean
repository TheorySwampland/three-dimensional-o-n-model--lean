module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Window


/-! Changing the aperture of the inserted mass preserves both
the other slots and the integration domain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local

open MeasureTheory Network Network.Flow Module
open UniqueCFT.Rigidity.Arc (Jet)
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Placement (Layout)
open Flow.Slot (Mass)
open scoped Topology Classical

variable {κ A : Type} {F : Network.Flow.Frame κ} {u q v s : ℝ} {k n : ℕ}
    {L : Layout F u u k} {S : Set (Point 2)} {a : Spacing}


namespace Window

variable (h : Window F q u k S a) (c : Spacing)

def reduced : Fin (k+1) → Spacing :=
  Fin.cons ⟨h.zoom.val*c.val,mul_pos h.zoom.property c.property⟩ h.scale

variable {c} (hc : c.val ≤ a.val) (hp : ∃ p : ℤ, c.val = F.period^p)

include hc in
theorem smaller (y : S) (i : Fin (k+1)) :
    (h.reduced c i).val ≤ ((h.layout y).scale i).val := by
  cases i using Fin.cases with
  | zero =>
    rw [h.aperture]
    exact mul_le_mul_of_nonneg_left hc h.zoom.property.le
  | succ i =>
    rw [h.fixed]
    exact le_rfl

include hp in
theorem restricted (y : S) (i : Fin (k+1)) : ∃ p : ℤ, (h.reduced c i).val = F.period^p := by
  cases i using Fin.cases with
  | zero =>
    obtain ⟨l,hl⟩ := h.period
    obtain ⟨r,hr⟩ := hp
    exact ⟨l+r,(congrArg₂ (· * ·) hl hr).trans (zpow_add₀ F.period_pos.ne' _ _).symm⟩
  | succ i =>
    have he := (h.layout y).period i.succ
    rw [h.fixed] at he
    exact he

def narrowLayout (hq : 0 ≤ q) (hc : c.val ≤ a.val) (hp : ∃ p : ℤ, c.val = F.period^p)
    (y : S) : Layout F q u (k+1) where
  center := (h.layout y).center
  scale := h.reduced c
  small i := (h.smaller hc y i).trans ((h.layout y).small i)
  period := h.restricted hp y
  inside i := (add_le_add le_rfl (mul_le_mul_of_nonneg_right (h.smaller hc y i) hq)).trans
    ((h.layout y).inside i)
  apart i j hij := (add_le_add (mul_le_mul_of_nonneg_right (h.smaller hc y i) hq)
    (mul_le_mul_of_nonneg_right (h.smaller hc y j) hq)).trans ((h.layout y).apart i j hij)

def narrow (hq : 0 ≤ q) (hc : c.val ≤ a.val) (hp : ∃ p : ℤ, c.val = F.period^p) :
    Window F q u k S c where
  zoom := h.zoom
  period := h.period
  center := h.center
  scale := h.scale
  layout := h.narrowLayout hq hc hp
  head := h.head
  tail := h.tail
  aperture _ := rfl
  fixed _ _ := rfl
  measurable := h.measurable
  finite := h.finite

end Window

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local
end
