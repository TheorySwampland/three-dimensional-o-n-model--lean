module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Radial.Nested

/-! Enlarge the observation sphere without changing the two physical
readings. Dilation occurs on the interior vector alone. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Spherical

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel)
open Stress.Shear.Net
open Stress.Shear.Net.Window (Atom reflected placed radial)
open Stress.Insertion.Radial (BoundedOrbit)
open Current.Lattice.Unique (regionSpace)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

open Uniqueness.Rank.Radial.Wall.Read (atom scale_valid)
open Stress.Shear.Net.Window (radial_eq interior_of_valid raw)
open Stress.Multiple.Expansion.Window
open Stress.Insertion.Radial (flow flow_symm UnitRadius)
open Letter.Packet.Field.Radial (reflected_shrink)

theorem equal_of_reads {x y : Hall K Δ}
    (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (h : ∀ a : Word, ⟪x,radial K Δ (atom a).val⟫ =
      ⟪y,radial K Δ (atom a).val⟫) :
    x = y := by
  let z := x-y
  obtain ⟨N,a,c,hr⟩ := image_exact hc (innerSL ℝ z) z
  refine sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp ?_)
  change ⟪z,z⟫ = 0
  change ⟪z,∑ i, c i • Word.vector (magneticExtension K) Δ (a i)⟫ =
    ⟪z,z⟫ at hr
  rw [← hr,inner_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have he := h (a i)
  rw [Stress.Shear.Net.Window.radial_eq hc (show (atom (a i)).val.valid from (a i).valid)] at he
  rw [real_inner_smul_right,inner_sub_left]
  exact mul_eq_zero_of_right _ (sub_eq_zero.mpr he)

variable (s : Data Q K Δ) (x : Point 2) {r R t : Spacing}

theorem reflect_word (hr : r.val = R.val * t.val) (ht : t.val ≤ 1) (w : Word) :
    ∃ b : Atom, radial K Δ b.val =
      flow (magneticExtension K) Δ t.val
        (radial K Δ (atom w).val) ∧
      reflected s.products Δ x r b = reflected s.products Δ x R (atom w) := by
  have hv : (w.block.place Δ t 0).valid :=
    scale_valid (Table.ofWords_valid (fun _ : Unit => w) (fun _ => 1)) Δ ht ()
  let b : Atom := ⟨_,interior_of_valid hv⟩
  refine ⟨b,?_,?_⟩
  · rw [radial_eq s.conformal hv,radial_eq s.conformal
      (show (atom w).val.valid from w.valid)]
    exact placed_window s.conformal s.bounded ht w.l w.valid
  exact congrArg (raw s.products) (reflected_shrink x hr w.block (atom w).property.1)

theorem nested (hr : r.val = R.val * t.val) (ht : t.val ≤ 1) (P : Inner Q x r) :
    let P' : Inner Q x R := ⟨P.val,Stress.Shear.Net.Law.localSpace_mono _ _
      (show r.val ≤ R.val by rw [hr]; exact mul_le_of_le_one_right R.property.le ht) P.property⟩
    inward s x R P' = flow (magneticExtension K) Δ t.val (inward s x r P) := by
  intro P'
  apply equal_of_reads s.conformal
  intro w
  obtain ⟨b,hb,he⟩ := reflect_word s x hr ht w
  rw [flow_symm s.conformal s.bounded
    (show UnitRadius t.val from ⟨t.property,ht⟩),← hb,← inward_inner,← inward_inner,he]

theorem crossed (hr : r.val = R.val * t.val) (ht : t.val ≤ 1)
    (P : Inner Q x r) (F : Outer s x R) :
    ⟪(P : Ambient Q),(F : Ambient Q)⟫ =
      ⟪flow (magneticExtension K) Δ t.val (inward s x r P),
        outward s x R F⟫ := by
  rw [← nested s x hr ht P,← pairing]

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
