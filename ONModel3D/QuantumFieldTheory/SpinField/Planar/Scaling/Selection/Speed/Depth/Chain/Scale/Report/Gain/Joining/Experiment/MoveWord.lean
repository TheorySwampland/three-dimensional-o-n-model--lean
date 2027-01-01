module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Layout

/-! Conjugate a word layout into a different one. The two patterns have the same slot order and the second layout has rotated centers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Critical Reference
open Selection.Network Selection.Network.Flow Finset
open Recovery.Letter.Restart.Symmetry (Group3 point_linear)
open Selection.Network.Flow.Slot (Local Mass Room point)
open Selection.Letter.Period.Magnetic
open Selection.Letter.Period.Magnetic.Recovery.Full (polarity_local)
open Selection.Letter.Period.Magnetic.Initial.Place (Invariant)
open Selection.Letter.Period.Magnetic.Placement (Layout)
open Calibration.Gap.Physical (located located_iff)
open Calibration.Symmetry
open Calibration.Symmetry.Cube (item turn push push_point Same probe)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open scoped Classical

namespace Price

variable {κ : Type} {F : Frame κ} {u γ : ℝ} {η : Wide} {k : ℕ}
    {L T : Selection.Letter.Period.Magnetic.Placement.Layout F u u k} {g : Group3}

structure Moves (L T : Selection.Letter.Period.Magnetic.Placement.Layout F u u k) (g : Group3) : Prop where
  center : ∀ i, point_linear g.1 (L.center i) = T.center i
  scale : ∀ i, L.scale i = T.scale i

variable (hm : Moves L T g)
include hm

theorem Moves.item_at (i : Fin k) (x : Item) :
    item g (located L i x) = located T i (item g x) := by
  have hc (v : QFTInfra.Foundation.Point 2) :
      point_linear g.1 ((L.scale i).val • v + L.center i) =
        (T.scale i).val • point_linear g.1 v + T.center i := by
    rw [map_add,map_smul,hm.center,hm.scale]
  rw [located,located,hm.scale]
  rw [hm.scale] at hc
  rcases x with ⟨z,r,j⟩|⟨z,r,j⟩
  · exact congrArg Sum.inl (Prod.ext (hc z) rfl)
  exact congrArg Sum.inr (Prod.ext (hc z) rfl)

theorem Moves.nodes (x : Fin k → Local F u) :
    Mark.Tree.nodes (Cube.turn g (L.assemble x)).val =
      Mark.Tree.nodes (T.assemble (fun i => Cube.turn g (x i))).val := by
  ext z
  rw [Cube.turn,Cube.nodes,mem_image,located_iff]
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨i,hi⟩ := (located_iff L x y).mp hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    refine ⟨i,mem_image.mpr ⟨item g a,?_,(hm.item_at _ _).symm⟩⟩
    rw [Cube.turn,Cube.nodes]
    exact mem_image_of_mem _ ha
  rintro ⟨i,hi⟩
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
  rw [Cube.turn,Cube.nodes] at hy
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
  exact ⟨_,(located_iff L x _).mpr ⟨i,mem_image_of_mem _ ha⟩,hm.item_at i a⟩

theorem Moves.atoms (h : Room F u η γ) {W : Mass F u →L[ℝ] ℝ}
    (hp : Calibration.Gap.Fan.Permutes η W) (x : Fin k → Local F u) :
    W (push g (L.product η h.fit.one h.upper (point η ∘ x))) =
      W (T.product η h.fit.one h.upper (fun i => push g (point η (x i)))) := by
  simp only [Function.comp_def,L.product_point,push_point]
  rw [(T.product η h.fit.one h.upper).map_smul_univ (fun i => polarity g.2 (x i).val)
    (fun i => point η (Cube.turn g (x i))),T.product_point,polarity_local,map_smul,map_smul]
  exact congrArg (_ • ·) (hp _ _ (hm.nodes x))

end Price
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
