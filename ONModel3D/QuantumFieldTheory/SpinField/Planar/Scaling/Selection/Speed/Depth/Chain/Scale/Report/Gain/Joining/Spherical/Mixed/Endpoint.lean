module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.State

/-! One label table for an indexed diagram. Original magnetic
points already have their destination coordinates. At every cut
the legs are transported from the source chart of that chain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Speed.Depth.Radial.Magnetic.Word
open Network
variable {κ J : Type} [CommRing J] [Algebra ℝ J]
    (b : Book κ) (L : Space J →ₗ[J] J) (D : Module.End J (κ → J))
    (B : Spacing) {s : Diagram.Shape} (x p : Diagram.Data s)
    (z : Diagram.Chain s → Atlas.Space) (w : Atlas.Space)

def labels : Cut.Atom s → Leg
  | .inl i => p.1 i
  | .inr v => leg (z v.1) w (b.labels B x (.inr v))

open Stress.Insertion.Radial (Word)

omit [Algebra ℝ J] in
theorem points (i : Diagram.Chain s) (j : ℕ) (a : Word) (y : Fin a.length → Point 2) :
    ((Cut.points i j a y).map (token J ∘ labels b B x p z w)).prod =
      lift J (z i) w (word J ((⟨a.length,y,a.label⟩ : Network.Flow.Pattern).at b.unit (Book.sphere B (x.2 i) j))) := by
  rw [← b.place B x (a := token J ∘ b.labels B x) (fun _ => rfl)]
  rw [Cut.points,Multiset.map_map,Multiset.map_map]
  change (∏ k : Fin a.length, token J (leg (z i) w (b.labels B x (.inr (i,j,y k,a.label k))))) =
    lift J (z i) w (∏ k : Fin a.length, token J (b.labels B x (.inr (i,j,y k,a.label k))))
  rw [map_prod]
  exact prod_congr rfl fun _ _ => (lift_token ..).symm


theorem inward (i : Diagram.Chain s) (j : ℕ) (k : κ) :
    Source.value L (token J ∘ labels b B x p z w) (Book.key D)
      (((b.scheme s).wall i j).inside k) =
      lift J (z i) w (b.front J (Book.sphere B (x.2 i) j) k) := by
  rw [Book.scheme,Cut.scheme]
  dsimp only
  rw [Source.combine,Book.front,map_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [Source.word,points,map_smul]
  rfl

theorem outward (i : Diagram.Chain s) (j : ℕ) (k : κ) :
    Source.value L (token J ∘ labels b B x p z w) (Book.key D)
      (((b.scheme s).wall i j).outside k) =
      lift J (z i) w (b.rear J (Book.sphere B (x.2 i) j) k) := by
  rw [Book.scheme,Cut.scheme]
  dsimp only
  rw [Source.combine,Book.rear,map_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [Source.word,points,map_smul]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed
end
