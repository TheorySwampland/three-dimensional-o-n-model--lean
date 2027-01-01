module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Product.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Layout

/-! Rigid motions match the unordered output nodes across different dependent layouts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn

open Network Network.Flow
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 site point_linear)
open Acceleration
open Calibration.Symmetry
open Support (Space Fiber Layout)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v r s : ℝ} {X Y X' Y' : Finset Site}
    {η θ : Wide} {g : Group3} {n m l : ℕ} {P : Fin n → Finset Site}
    {Q : Fin m → Finset Site} {e : Fin n ≃ Fin m}
open Finset
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Initial.Place (act stack_mem)
open Recovery.Letter.Restart.Symmetry (embed_site point_linear_apply)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {L : Layout F u v r s P X} {R : Layout F u v r s Q Y}

structure Matches (g : Group3) (e : Fin n ≃ Fin m)
    (L : Layout F u v r s P X) (R : Layout F u v r s Q Y) : Prop where
  scale : ∀ i, R.scale (e i) = L.scale i
  center : ∀ i, R.center (e i) = point_linear g.1 (L.center i)

theorem Matches.act (h : Matches g e L R) (i : Fin n) (x : Item) :
    Cube.item g (act (L.center i,L.scale i) x) =
      act (R.center (e i),R.scale (e i)) (Cube.item g x) := by
  rw [h.scale,h.center]
  have he (y : QFTInfra.Foundation.Point 2) :
      point_linear g.1 ((L.scale i).val • y + L.center i) =
        (L.scale i).val • point_linear g.1 y + point_linear g.1 (L.center i) := by
    rw [map_add,map_smul]
  rcases x with ⟨z,a,b⟩|⟨z,a,b⟩
  · exact congrArg Sum.inl (Prod.ext (he z) rfl)
  exact congrArg Sum.inr (Prod.ext (he z) rfl)

theorem assembled (L : Layout F u v r s P X) (x : ∀ i, Fiber F u r (P i)) (z : Item) :
    z ∈ nodes (L.assemble x).val ↔
      ∃ i, z ∈ (nodes (x i).val).image (act (L.center i,L.scale i)) := by
  change z ∈ nodes (Placement.stack _) ↔ _
  rw [stack_mem]
  exact exists_congr fun i => by
    change z ∈ nodes (Placement.place (L.center i) (L.scale i) (x i).val) ↔ _
    rw [show nodes (Placement.place (L.center i) (L.scale i) (x i).val) =
      (nodes (x i).val).image (act (L.center i,L.scale i)) from
        Initial.Place.nodes (L.center i,L.scale i) (x i).val]


theorem Matches.nodes_eq (h : Matches g e L R)
    (x : ∀ i, Fiber F u r (P i)) (y : ∀ j, Fiber F u r (Q j))
    (he : ∀ i, (nodes (x i).val).image (Cube.item g) = nodes (y (e i)).val) :
    (nodes (L.assemble x).val).image (Cube.item g) = nodes (R.assemble y).val := by
  ext z
  rw [mem_image,assembled]
  constructor
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨i,hi⟩ := (assembled ..).mp ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hi
    exact ⟨e i,mem_image.mpr ⟨_,(he i) ▸ mem_image_of_mem (Cube.item g) hb,(h.act i b).symm⟩⟩
  rintro ⟨j,hj⟩
  obtain ⟨i,rfl⟩ := e.surjective j
  rw [← he i] at hj
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
  exact ⟨_,(assembled L x _).mpr ⟨i,mem_image_of_mem _ ha⟩,h.act i a⟩

theorem polarity_assemble (g : Group3) (L : Layout F u v r s P X)
    (x : ∀ i, Fiber F u r (P i)) :
    polarity g.2 (L.assemble x).val = ∏ i, polarity g.2 (x i).val := by
  change polarity g.2 (Placement.stack (L.family x)) = _
  rw [Letter.Period.Magnetic.Recovery.Full.polarity_stack]
  refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
  let f := Initial.Place.act (L.center i,L.scale i)
  let b (a : Item) := if a.marks = 0 then g.2.sign a.pin.2.2 else 1
  change b (f ((x i).val.2 j)) = b ((x i).val.2 j)
  cases (x i).val.2 j <;> rfl


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn
end
