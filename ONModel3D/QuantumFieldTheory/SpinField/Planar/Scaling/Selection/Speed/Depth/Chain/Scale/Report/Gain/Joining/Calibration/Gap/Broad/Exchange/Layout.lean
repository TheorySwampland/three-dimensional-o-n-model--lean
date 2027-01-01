module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Exchange.Swap

/-! The exceptional slot is moved with all the ordinary slots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Exchange

open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube (action item turn nodes push_point cancel_point eval_push tested_push)
open Network Network.Flow Finset
open Recovery.Letter.Restart.Symmetry (Group3 point_linear)
open Slot (Local Mass Room point)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Recovery.Full (polarity_local)
open Symmetry.Cube (valid family_cancel)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u γ : ℝ} {η : Wide} {k n : ℕ}
    {L : Layout F u k} {P : Layout F u n} {g : Group3} {e : Fin k ≃ Fin n}

structure Matches (L : Layout F u k) (P : Layout F u n) (g : Group3) (e : Fin k ≃ Fin n) : Prop where
  center : ∀ i, P.center (e i) = point_linear g.1 (L.center i)
  room : ∀ i, P.room (e i) = L.room i
  scale : ∀ i, P.scale (e i) = L.scale i

variable (hm : Matches L P g e)
include hm

theorem Matches.act (i : Fin k) (x : Item) :
    item g⁻¹ (P.locate (e i) x) = L.locate i (item g⁻¹ x) := by
  have hc (v : QFTInfra.Foundation.Point 2) :
      point_linear (g⁻¹).1 ((L.scale i).val • v + point_linear g.1 (L.center i)) =
        (L.scale i).val • point_linear (g⁻¹).1 v + L.center i := by
    rw [map_add,map_smul,show point_linear (g⁻¹).1 (point_linear g.1 (L.center i)) = L.center i
      by simpa using cancel_point g.1⁻¹ (L.center i)]
  rw [Layout.locate,Layout.locate,hm.center,hm.scale]
  rcases x with ⟨z,r,j⟩|⟨z,r,j⟩
  · exact congrArg Sum.inl (Prod.ext (hc z) rfl)
  exact congrArg Sum.inr (Prod.ext (hc z) rfl)

theorem Matches.allowed (x : Fin n → Local F u) :
    P.allowed x ↔ L.allowed (fun i => turn g⁻¹ (x (e i))) := by
  constructor
  · intro h i
    have ht := valid g⁻¹ (h (e i))
    rw [hm.room] at ht
    exact ht
  intro h i
  obtain ⟨j,rfl⟩ := e.surjective i
  have ht := valid g (h j)
  rw [hm.room]
  change Slot.ValidLocal F (L.room j) (Symmetry.Cube.family g (Symmetry.Cube.family g⁻¹ (x (e j)).val)) at ht
  rwa [family_cancel] at ht

theorem Matches.assemble (x : Fin n → Local F u) (hx : P.allowed x) :
    Mark.Tree.nodes (turn g⁻¹ (P.assemble x)).val =
      Mark.Tree.nodes (L.assemble (fun i => turn g⁻¹ (x (e i)))).val := by
  ext z
  rw [turn,Symmetry.Cube.nodes,mem_image,L.nodes_iff _ ((hm.allowed x).mp hx)]
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨i,hi⟩ := (P.nodes_iff x hx y).mp hy
    obtain ⟨j,rfl⟩ := e.surjective i
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    refine ⟨j,mem_image.mpr ⟨item g⁻¹ a,?_,(hm.act _ _).symm⟩⟩
    rw [turn,Symmetry.Cube.nodes]
    exact mem_image_of_mem _ ha
  rintro ⟨i,hi⟩
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
  rw [turn,Symmetry.Cube.nodes] at hy
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
  exact ⟨_,(P.nodes_iff x hx _).mpr ⟨e i,mem_image_of_mem _ ha⟩,hm.act i a⟩

omit hm in
theorem sign (x : Fin n → Local F u) (hx : P.allowed x) (g : Group3) :
    polarity g.2 (P.assemble x).val = ∏ i, polarity g.2 (x i).val := by
  rw [P.assembled _ hx,Letter.Period.Magnetic.Recovery.Full.polarity_stack]
  refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
  let f := Initial.Place.act (P.center i,P.scale i)
  let b (a : Item) := if a.marks = 0 then g.2.sign a.pin.2.2 else 1
  change b (f ((x i).val.2 j)) = b ((x i).val.2 j)
  cases (x i).val.2 j <;> rfl

theorem Matches.atom (h : Room F u η γ) {T : Mass F u →L[ℝ] ℝ} (hp : Gap.Fan.Permutes η T)
    (x : Fin n → Local F u) :
    T (action g (P.product η h.fit.one h.upper (point η ∘ x))) =
      T (L.product η h.fit.one h.upper (fun i => action g (point η (x (e i))))) := by
  simp only [Function.comp_def,action,P.product_point,push_point]
  rw [(L.product η h.fit.one h.upper).map_smul_univ (fun i => polarity (g⁻¹).2 (x (e i)).val)
    (fun i => point η (turn g⁻¹ (x (e i)))),L.product_point,
    Equiv.prod_comp e (fun i => polarity (g⁻¹).2 (x i).val)]
  by_cases hx : P.allowed x
  · rw [ite_eq_left hx,ite_eq_left ((hm.allowed x).mp hx),push_point,sign x hx,map_smul,map_smul]
    exact congrArg (_ • ·) (hp _ _ (hm.assemble x hx))
  rw [ite_eq_right hx,ite_eq_right (mt (hm.allowed x).mpr hx),map_zero,smul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Exchange
end
