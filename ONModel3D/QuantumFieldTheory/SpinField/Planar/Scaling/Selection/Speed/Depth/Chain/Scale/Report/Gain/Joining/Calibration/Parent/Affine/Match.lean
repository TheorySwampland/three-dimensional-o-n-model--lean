module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine.Pair

/-! Rigid motions match the unordered output nodes across different dependent layouts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine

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
open Turn (polarity_assemble tested_slot assembled)
open Finset
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Initial.Place (act stack_mem)
open Recovery.Letter.Restart.Symmetry (embed_site point_linear_apply)
open Stress.Fixed.Construction.Mesh.Root (embed)

open QFTInfra.Foundation (Point)
variable {a b : Point 2}
variable {L : Layout F u v r s P X} {R : Layout F u v r s Q Y}


structure Fits (g : Group3) (a b : Point 2) (e : Fin n ≃ Fin m)
    (L : Layout F u v r s P X) (R : Layout F u v r s Q Y) : Prop where
  scale : ∀ i, R.scale (e i) = L.scale i
  center : ∀ i, (L.scale i).val • a + R.center (e i) = point_linear g.1 (L.center i) + b

theorem Fits.act (h : Fits g a b e L R) (i : Fin n) (x : Item) :
    image g b (act (L.center i,L.scale i) x) =
      act (R.center (e i),R.scale (e i)) (image g a x) := by
  rw [h.scale]
  have he (y : Point 2) :
      point_linear g.1 ((L.scale i).val • y + L.center i) + b =
        (L.scale i).val • (point_linear g.1 y + a) + R.center (e i) := by
    rw [map_add,map_smul,smul_add,add_assoc,add_assoc,h.center]
  rcases x with ⟨z,c,d⟩|⟨z,c,d⟩
  · exact congrArg Sum.inl (Prod.ext (he z) rfl)
  exact congrArg Sum.inr (Prod.ext (he z) rfl)

theorem Fits.nodes_eq (h : Fits g a b e L R)
    (x : ∀ i, Fiber F u r (P i)) (y : ∀ j, Fiber F u r (Q j))
    (he : ∀ i, (nodes (x i).val).image (image g a) = nodes (y (e i)).val) :
    (nodes (L.assemble x).val).image (image g b) = nodes (R.assemble y).val := by
  ext z
  rw [mem_image,assembled]
  constructor
  · rintro ⟨w,ha,rfl⟩
    obtain ⟨i,hi⟩ := (assembled ..).mp ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hi
    exact ⟨e i,mem_image.mpr ⟨_,(he i) ▸ mem_image_of_mem (image g a) hb,(h.act i b).symm⟩⟩
  rintro ⟨j,hj⟩
  obtain ⟨i,rfl⟩ := e.surjective j
  rw [← he i] at hj
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
  exact ⟨_,(assembled L x _).mpr ⟨i,mem_image_of_mem _ ha⟩,h.act i a⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine
end
