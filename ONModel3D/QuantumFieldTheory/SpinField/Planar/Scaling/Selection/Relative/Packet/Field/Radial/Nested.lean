module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Radial.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Increment

/-! Enlarging a concentric sphere amounts to applying the compact
radial flow. It suffices to dilate the reflected testing word. The
ordinary interior observable itself can have arbitrary overlaps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Radial

open Critical MeasureTheory QFTInfra.Foundation Stress
open Equator.Rigid (normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space atom equal_of_reads scale_valid)
open Stress.Shear.Net.Window (Atom reflected radial radial_eq interior_of_valid raw)
open Stress.Multiple.Expansion.Window
open Stress.Insertion.Radial (flow flow_symm UnitRadius)
open Recovery.Layer.Match.Sphere (rev kelvin_scale)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} (s : System Q Δ) (x : Point 2) {r R t : Spacing}

theorem reflected_shrink (hr : r.val = R.val * t.val) (a : Block) (h : a.good) :
    ((a.place Δ t 0).invert Δ).place Δ r x = (a.invert Δ).place Δ R x := by
  have he : width r (rev t) = R :=
    Subtype.ext (show r.val * t.val⁻¹ = R.val by rw [hr,mul_inv_cancel_right₀ t.property.ne'])
  have hf : placeTest Δ r x ∘ (kelvin Δ ∘ (placeTest Δ t 0 ∘ a.f)) =
      placeTest Δ R x ∘ (kelvin Δ ∘ a.f) := by
    funext i
    simp only [Function.comp_apply,kelvin_scale Δ t (h i),placeTest_comp,he,smul_zero,zero_add]
  exact congrArg (fun f => Block.mk a.n a.l f) hf

theorem reflect_word (hr : r.val = R.val * t.val) (ht : t.val ≤ 1) (w : Word) :
    ∃ b : Atom, radial (normalizedKernel Q) Δ b.val =
      flow (magneticExtension (normalizedKernel Q)) Δ t.val
        (radial (normalizedKernel Q) Δ (atom w).val) ∧
      reflected s.regular.products Δ x r b = reflected s.regular.products Δ x R (atom w) := by
  have hv : (w.block.place Δ t 0).valid :=
    scale_valid (Table.ofWords_valid (fun _ : Unit => w) (fun _ => 1)) Δ ht ()
  let b : Atom := ⟨_,interior_of_valid hv⟩
  refine ⟨b,?_,?_⟩
  · rw [radial_eq s.geometry.conformal hv,radial_eq s.geometry.conformal
      (show (atom w).val.valid from w.valid)]
    exact placed_window s.geometry.conformal s.geometry.bounded ht w.l w.valid
  exact congrArg (raw s.regular.products) (reflected_shrink x hr w.block (atom w).property.1)

theorem nested (hr : r.val = R.val * t.val) (ht : t.val ≤ 1) (P : interior Q x r) :
    let P' : interior Q x R := ⟨P.val,Stress.Shear.Net.Law.localSpace_mono _ _
      (show r.val ≤ R.val by rw [hr]; exact mul_le_of_le_one_right R.property.le ht) P.property⟩
    inward s x R P' = flow (magneticExtension (normalizedKernel Q)) Δ t.val (inward s x r P) := by
  intro P'
  apply equal_of_reads s.geometry.conformal
  intro w
  obtain ⟨b,hb,he⟩ := reflect_word s x hr ht w
  rw [flow_symm s.geometry.conformal s.geometry.bounded
    (show UnitRadius t.val from ⟨t.property,ht⟩),← hb,← inward_inner,← inward_inner,he]

theorem crossed (hr : r.val = R.val * t.val) (ht : t.val ≤ 1)
    (P : interior Q x r) (F : exterior s x R) :
    ⟪(P : Ambient Q),(F : Ambient Q)⟫ =
      ⟪flow (magneticExtension (normalizedKernel Q)) Δ t.val (inward s x r P),
        outward s x R F⟫ := by
  rw [← nested s x hr ht P,← pairing]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Radial
end
