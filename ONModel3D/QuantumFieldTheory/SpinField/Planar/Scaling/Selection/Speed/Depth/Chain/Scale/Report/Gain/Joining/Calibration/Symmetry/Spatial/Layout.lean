module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Spatial.Weight

/-! A motion of the child array keeps its disjoint balls and
intertwines placement with turning the individual child graphs.
The enumeration of the resulting nodes is immaterial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Spatial

open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube (action item turn nodes push_point cancel_point eval_push tested_push)
open Network Network.Flow Finset
open Recovery.Letter.Restart.Symmetry (Group3 point_linear)
open Slot (Local Mass Room point)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Recovery.Full (polarity_local)
open Placement (Layout)
open Gap.Physical (located located_iff)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u γ : ℝ} {η : Wide} {k n : ℕ}
    {L : Layout F u u k} {P : Layout F u u n} {g : Group3} {e : Fin k ≃ Fin n}

structure Matches (L : Layout F u u k) (P : Layout F u u n) (g : Group3) (e : Fin k ≃ Fin n) : Prop where
  center : ∀ i, P.center (e i) = point_linear g.1 (L.center i)
  scale : ∀ i, P.scale (e i) = L.scale i

variable (hm : Matches L P g e)
include hm

theorem Matches.act (i : Fin k) (x : Item) :
    item g⁻¹ (located P (e i) x) = located L i (item g⁻¹ x) := by
  have hc (v : QFTInfra.Foundation.Point 2) :
      point_linear (g⁻¹).1 ((L.scale i).val • v + point_linear g.1 (L.center i)) =
        (L.scale i).val • point_linear (g⁻¹).1 v + L.center i := by
    rw [map_add,map_smul,show point_linear (g⁻¹).1 (point_linear g.1 (L.center i)) = L.center i
      by simpa using cancel_point g.1⁻¹ (L.center i)]
  rw [located,located,hm.center,hm.scale]
  rcases x with ⟨z,r,j⟩|⟨z,r,j⟩
  · exact congrArg Sum.inl (Prod.ext (hc z) rfl)
  exact congrArg Sum.inr (Prod.ext (hc z) rfl)

theorem Matches.assemble (x : Fin n → Local F u) :
    Mark.Tree.nodes (turn g⁻¹ (P.assemble x)).val =
      Mark.Tree.nodes (L.assemble (fun i => turn g⁻¹ (x (e i)))).val := by
  ext z
  rw [turn,Cube.nodes,mem_image,located_iff]
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨i,hi⟩ := (located_iff P x y).mp hy
    obtain ⟨j,rfl⟩ := e.surjective i
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    refine ⟨j,mem_image.mpr ⟨item g⁻¹ a,?_,(hm.act _ _).symm⟩⟩
    rw [turn,Cube.nodes]
    exact mem_image_of_mem _ ha
  rintro ⟨i,hi⟩
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
  rw [turn,Cube.nodes] at hy
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
  exact ⟨_,(located_iff P x _).mpr ⟨e i,mem_image_of_mem _ ha⟩,hm.act i a⟩

theorem Matches.atom (h : Room F u η γ) {T : Mass F u →L[ℝ] ℝ} (hp : Gap.Fan.Permutes η T)
    (x : Fin n → Local F u) :
    T (action g (P.product η h.fit.one h.upper (point η ∘ x))) =
      T (L.product η h.fit.one h.upper (fun i => action g (point η (x (e i))))) := by
  simp only [Function.comp_def,action,P.product_point,push_point]
  rw [(L.product η h.fit.one h.upper).map_smul_univ (fun i => polarity (g⁻¹).2 (x (e i)).val)
    (fun i => point η (turn g⁻¹ (x (e i)))),L.product_point,polarity_local,
    Equiv.prod_comp e (fun i => polarity (g⁻¹).2 (x i).val),map_smul,map_smul]
  exact congrArg (_ • ·) (hp _ _ (hm.assemble x))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Spatial
end
