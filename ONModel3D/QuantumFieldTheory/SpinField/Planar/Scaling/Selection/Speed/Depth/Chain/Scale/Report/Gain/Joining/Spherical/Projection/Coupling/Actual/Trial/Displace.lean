module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Limit

/-! Slide precisely the points missing from the second chart. This algebra
map fixes all admissible local outputs and preserves every collision. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Polar

open Spherical Spherical.Mixed.Magnetic
open Finset Network Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Speed.Depth.Radial.Magnetic.Word
open scoped Classical

variable (J : Type) [CommRing J] (z w : Atlas.Space) (t : Point 2)

def displace : Space J →ₐ[J] Space J :=
  substitute (fun x : Leg => token J (Slide.point z w t x.1,x.2))

theorem displace_token (x : Leg) :
    displace J z w t (token J x) = token J (Slide.point z w t x.1,x.2) := by
  rw [token,Cut.Free.token,displace,substitute_single,one_smul,Multiset.map_singleton,
    Multiset.prod_singleton]

theorem displace_word (O : Network.Flow.Family) :
    displace J z w t (word J O) = word J (Slide.moved z w t O) := by
  rw [word,word,map_prod]
  refine prod_congr rfl fun i _ => ?_
  rw [displace_token]
  change token J (Slide.point z w t (O.2 i).pin.1,(O.2 i).pin.2) =
    token J (Slide.point z w t (O.2 i).center,(O.2 i).pin.2)
  cases O.2 i <;> rfl

variable {J z w t}

theorem supported (ht : t ≠ 0) (x : Space J) :
    displace J z w t x ∈ allowed J z w := by
  induction x using word_induction with
  | h O _ =>
    rw [displace_word]
    exact Valid.word (v := Slide.moved z w t O) (fun _ => Slide.avoids z w t ht _)
  | ha a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | hs r y hy => rw [map_smul]; exact Submodule.smul_mem _ r hy

theorem fixed (t : Point 2) {x : Space J} (hx : x ∈ allowed J z w) :
    displace J z w t x = x := by
  refine Submodule.span_induction (p := fun y _ => displace J z w t y = y) ?_ (map_zero _)
    (fun _ _ _ _ ha hb => by rw [map_add,ha,hb])
    (fun _ _ _ hy => by rw [map_smul,hy]) hx
  rintro _ ⟨O,hO,rfl⟩
  rw [displace_word,word,word]
  refine prod_congr rfl fun i _ => ?_
  change token J (Slide.point z w t (O.2 i).center,(O.2 i).pin.2) = _
  rw [Slide.point,ite_eq_left (hO i)]
  cases O.2 i <;> rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Polar
end
