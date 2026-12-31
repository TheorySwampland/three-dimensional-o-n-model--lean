module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Nested
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Local

/-! A fixed window has a bounded orbit by covariance of the ordinary law. The reflection identity upgrades this bound to radial contraction without any assumptions on the point orbit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Spherical

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel)
open Stress.Shear.Net
open Stress.Shear.Positive (vacuum)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

open Multiple.Expansion.Window
open Stress.Shear.Net.Window (radial raw radial_inner interior_of_valid Interior)
open Letter.Packet.Field.Radial (reflected_shrink)
open Uniqueness.Rank.Radial.Wall.Read (scale_valid)

variable {r : Spacing}

theorem scaled_valid (w : Word) (Δ : ℝ) (hr : r.val ≤ 1) :
    (w.block.place Δ r 0).valid :=
  scale_valid (Table.ofWords_valid (fun _ : Unit => w) (fun _ => 1)) Δ hr ()

private theorem twice (a : Block) (Δ : ℝ) (r : Spacing) :
    (a.place Δ r 0).place Δ r 0 = a.place Δ (width r r) 0 := by
  have he : placeTest Δ r 0 ∘ (placeTest Δ r 0 ∘ a.f) =
      placeTest Δ (width r r) 0 ∘ a.f := by
    funext i
    simp only [Function.comp_apply,placeTest_comp,smul_zero,zero_add]
  exact congrArg (fun f => Block.mk a.n a.l f) he

variable (hm : Collision.HasProducts Q) (h : RepresentsCompactMoments Q K)
    (hl : ConformalLaw Q Δ) (hc : (magneticExtension K).IsConformal (fun _ => Δ))

include hm h hl hc

private theorem radial_bound {a : Block} (ha : Interior a) :
    ‖radial K Δ a‖^2 ≤ ‖raw hm a‖^2 := by
  have he : ‖raw hm (a.invert Δ)‖ = ‖raw hm a‖ := by
    have he' := Window.invert_inner hm hl ha.1 ha.1
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at he'
    simpa only [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt he'
  rw [← real_inner_self_eq_norm_sq,radial_inner hm h hc ha ha]
  exact (real_inner_le_norm _ _).trans_eq (by rw [he,sq])

private theorem growth_identity (w : Word) (hr : r.val ≤ 1) :
    ‖radial K Δ (w.block.place Δ r 0)‖^2 =
      ⟪radial K Δ w.block,radial K Δ (w.block.place Δ (width r r) 0)⟫ := by
  have hr' : (width r r).val ≤ 1 := (mul_le_of_le_one_right r.property.le hr).trans hr
  have ha : Interior w.block := interior_of_valid w.valid
  let b : Window.Atom := ⟨_,interior_of_valid (scaled_valid w Δ hr)⟩
  rw [← real_inner_self_eq_norm_sq,
    radial_inner hm h hc ha (interior_of_valid (scaled_valid w Δ hr'))]
  refine (Window.cross hm h hl hc 0 r b b).trans ?_
  change ⟪raw hm ((w.block.place Δ r 0).place Δ r 0),
    raw hm (((w.block.place Δ r 0).invert Δ).place Δ r 0)⟫ = _
  rw [twice,reflected_shrink 0 (r := r) (R := unitWidth) (t := r)
    (one_mul _).symm w.block ha.1,Block.place_id,real_inner_comm]

theorem word_shrink (w : Word) (hr : r.val ≤ 1) :
    ‖radial K Δ (w.block.place Δ r 0)‖ ≤ ‖radial K Δ w.block‖ := by
  let u (t : ℝ) := if ht : 0 < t then radial K Δ (w.block.place Δ ⟨t,ht⟩ 0) else 0
  have hu (s : Spacing) : u s.val = radial K Δ (w.block.place Δ s 0) := dite_eq_left s.property
  have h₁ : u 1 = radial K Δ w.block := (hu unitWidth).trans (congrArg _ (Block.place_id _ _))
  have hB : ∃ C, ∀ t : ℝ, 0 < t → t ≤ 1 → ‖u t‖^2 ≤ C * t^(0:ℝ) := by
    refine ⟨‖raw hm w.block‖^2,fun t ht ht' => ?_⟩
    let s : Spacing := ⟨t,ht⟩
    rw [Real.rpow_zero,mul_one,hu s]
    refine (radial_bound hm h hl hc (interior_of_valid (scaled_valid w Δ (r := s) ht'))).trans_eq ?_
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
    exact Window.place_inner hm hl (show w.block.valid from w.valid).compact
      (show w.block.valid from w.valid).compact s 0
  have he : ∀ t : ℝ, 0 < t → t ≤ 1 → ‖u t‖^2 = ⟪u 1,u (t*t)⟫ := by
    intro t ht ht'
    let s : Spacing := ⟨t,ht⟩
    rw [hu s,h₁,show u (t*t) = _ from hu (width s s)]
    exact growth_identity hm h hl hc w (r := s) ht'
  have hb := Insertion.Radial.growth u 0 hB he r.property hr
  rw [Real.rpow_zero,mul_one,h₁,hu r] at hb
  exact le_of_sq_le_sq hb (norm_nonneg _)

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
