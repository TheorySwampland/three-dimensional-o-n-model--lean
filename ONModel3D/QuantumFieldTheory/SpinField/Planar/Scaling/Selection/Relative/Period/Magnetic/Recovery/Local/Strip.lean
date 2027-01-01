module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Chamber
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Grid.Domain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Realize a whole strip in one chamber. The original cell
coordinates stay fixed during integration. -/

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


open Stress.Fixed.Construction.Mesh.Root (embed)
open Cylinder (extent_nonneg)

variable {D : Finset Site} {i : Site}

namespace Grid

theorem regular_core {κ : Type} {F : Network.Flow.Frame κ} {n : ℕ} {u : ℝ} (hv : 0 < v)
    (L : Layout F u u n) : Regular (core v L) :=
  (regular_cube hv).diff (finite_union fun i => ball _ (mul_pos (L.scale i).property hv))

end Grid

theorem strip_norm {y : Point 2} (hy : y ∈ strip v D i) : ‖y‖ ≤ ‖embed i‖ + 1 := by
  have hb : y - embed i ∈ Stress.Fixed.Construction.Mesh.Root.cell := by
    unfold strip at hy
    split at hy
    · exact hy.1
    exact hy
  have hd := Stress.Fixed.Construction.Mesh.Root.norm_offset_le (y - embed i)
  rw [Stress.Fixed.Construction.Mesh.Root.offset,Set.indicator_of_mem hb,id_eq] at hd
  exact (norm_le_norm_sub_add y (embed i)).trans (by linarith only [hd])

namespace Chamber

variable (B : Chamber F u D i) (h : Margin F q v u s a) (hu : u < 1/2) (hs : s ≤ 1)

def domain (v : ℝ) : Set (Point 2) := (fun x => B.zoom.val⁻¹ • x) ⁻¹' strip v D i

def product (a : Spacing) : Spacing := ⟨B.zoom.val*a.val,mul_pos B.zoom.property a.property⟩

include h hs in
theorem clearance : a.val*q + q ≤ v := by
  linarith only [h.gap,mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr h.inner.le)]

include h hu hs in
theorem gap : Gap (B.layout hu) q (B.domain v) (B.product a) := by
  have hp := h.positive.trans h.inner
  have hh := (Grid.regular_strip hp D i).bounded.measure_lt_top (μ := volume)
  refine ⟨(h.inner.trans h.outer).le,(mul_le_of_le_one_left a.property.le B.small).trans h.small,?_,?_,?_,
    (measurable_id'.const_smul B.zoom.val⁻¹) (strip_measurable _ _ _),?_⟩
  · obtain ⟨l,hl⟩ := B.period
    obtain ⟨r,hr⟩ := h.period
    exact ⟨l+r,(congrArg₂ (· * ·) hl hr).trans (zpow_add₀ F.period_pos.ne' _ _).symm⟩
  · intro x hx
    have he := strip_norm (show B.zoom.val⁻¹ • x ∈ strip v D i from hx)
    obtain ⟨y,hy⟩ : ∃ y : Point 2, B.zoom.val • y = x :=
      ⟨_,smul_inv_smul₀ B.zoom.property.ne' x⟩
    rw [← hy,inv_smul_smul₀ B.zoom.property.ne'] at he
    rw [← hy,norm_smul_of_nonneg B.zoom.property.le]
    change B.zoom.val * ‖y‖ + B.zoom.val * a.val * q ≤ u
    rw [mul_assoc,← mul_add]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ B.zoom.property.le) B.fit
    unfold span
    linarith only [he,extent_nonneg D,h.boundary,hp,hu]
  · intro x hx j
    have hd := mem_outside.mp ((mem_strip (h.outer.trans hu).le).mp
      (show B.zoom.val⁻¹ • x ∈ strip v D i from hx)).2 _ (D.equivFin.symm j).property
    change B.zoom.val * a.val * q + B.zoom.val*q ≤ ‖x-B.zoom.val • site D j‖
    have hm := mul_le_mul_of_nonneg_left ((clearance h hs).trans hd) B.zoom.property.le
    rwa [mul_add,← mul_assoc,← norm_smul_of_nonneg B.zoom.property.le,smul_sub,
      smul_inv_smul₀ B.zoom.property.ne'] at hm
  rw [domain,Measure.addHaar_preimage_smul volume (inv_ne_zero B.zoom.property.ne')]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hh

def push (y : strip v D i) : B.domain v :=
  ⟨B.zoom.val • y.val,show B.zoom.val⁻¹ • B.zoom.val • y.val ∈ strip v D i by
    rw [inv_smul_smul₀ B.zoom.property.ne']; exact y.property⟩

def window (h : Margin F q v u s a) (hu : u < 1/2) (hs : s ≤ 1) :
    Window F q u D.card (strip v D i) a where
  zoom := B.zoom
  period := B.period
  center := (B.layout hu).center
  scale := (B.layout hu).scale
  layout y := (B.gap h hu hs).layout (B.push y)
  head _ := rfl
  tail _ _ := rfl
  aperture _ := rfl
  fixed _ _ := rfl
  measurable := strip_measurable _ _ _
  finite := (Grid.regular_strip (h.positive.trans h.inner) _ _).bounded.measure_lt_top

end Chamber

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local
end
