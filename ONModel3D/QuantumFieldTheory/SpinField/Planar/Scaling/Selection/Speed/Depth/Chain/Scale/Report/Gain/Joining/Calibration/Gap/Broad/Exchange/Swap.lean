module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Spatial.Limit

/-! Transfer equality of unordered readings through the cut on each input radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Exchange

open Network Network.Flow Finset Function
open Slot (Local Mass point Room)
open Letter.Period.Magnetic
open Turn (Same)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u γ : ℝ} {η : Wide} {k : ℕ}
    (h : Room F u η γ) (L : Layout F u k)
    {T : Mass F u →L[ℝ] ℝ} (ht : Initial.Tested T) (hp : Gap.Fan.Permutes η T)

def observe (T : Mass F u →L[ℝ] ℝ) (V : Fin k → Mass F u) :=
  T (L.product η h.fit.one h.upper V)

include ht in
theorem separate : Initial.Separate (observe h L T) := by
  exact L.separate η h.fit.one h.upper T ht

theorem permitted {a b : Local F u} {v : ℝ}
    (hab : Mark.Tree.nodes a.val = Mark.Tree.nodes b.val) (ha : Slot.ValidLocal F v a.val) :
    Slot.ValidLocal F v b.val := by
  refine ⟨b.property.1,b.property.2.1,fun i => ?_⟩
  have hb : b.val.2 i ∈ Mark.Tree.nodes a.val := by
    rw [hab]
    exact Mark.Tree.mem_nodes.mpr ⟨i,rfl⟩
  obtain ⟨j,hj⟩ := Mark.Tree.mem_nodes.mp hb
  rw [← hj]
  exact ha.2.2 j

include ht hp in
theorem single (i : Fin k) {x y : Mass F u} (hs : Same η x y) (V : Fin k → Mass F u) :
    observe h L T (update V i x) = observe h L T (update V i y) := by
  refine Initial.Place.mixed η i x y (separate h L ht) (separate h L ht) (fun w => ?_) V
  let f := T.comp ((L.product η h.fit.one h.upper).toContinuousLinearMap (point η ∘ w) i)
  have he (z : Local F u) : f (point η z) =
      T (if L.allowed (update w i z) then point η (L.assemble (update w i z)) else 0) := by
    have hw : update (point η ∘ w) i (point η z) = point η ∘ update w i z := by
      funext j
      by_cases hj : j = i <;> simp [hj]
    change T (L.product η h.fit.one h.upper (update (point η ∘ w) i (point η z))) = _
    rw [hw,Function.comp_def,L.product_point]
  refine hs f (separate h L ht (point η ∘ w) i) ?_
  intro a b hab
  rw [he,he]
  have hn (j) : Mark.Tree.nodes (update w i a j).val = Mark.Tree.nodes (update w i b j).val := by
    by_cases hj : j = i
    · subst j; rw [update_self,update_self,hab]
    rw [update_of_ne hj,update_of_ne hj]
  have hh : L.allowed (update w i a) ↔ L.allowed (update w i b) :=
    ⟨fun ha j => permitted (hn j) (ha j),fun hb j => permitted (hn j).symm (hb j)⟩
  by_cases hx : L.allowed (update w i a)
  swap
  · rw [ite_eq_right hx,ite_eq_right (mt hh.mpr hx)]
  rw [ite_eq_left hx,ite_eq_left (hh.mp hx)]
  apply hp
  ext z
  rw [L.nodes_iff _ hx,L.nodes_iff _ (hh.mp hx)]
  refine exists_congr fun j => ?_
  by_cases hj : j = i
  · subst j
    rw [update_self,update_self,hab]
  rw [update_of_ne hj,update_of_ne hj]

theorem same_product {V W : Fin k → Mass F u} (hs : ∀ i, Same η (V i) (W i)) :
    Same η (L.product η h.fit.one h.upper V) (L.product η h.fit.one h.upper W) := by
  intro T ht hp
  have ha (S : Finset (Fin k)) : observe h L T (Gap.Release.swap S V W) = observe h L T V := by
    induction S using Finset.induction_on with
    | empty => rw [show Gap.Release.swap ∅ V W = V by funext i; simp [Gap.Release.swap]]
    | @insert i S h₀ ih =>
      have he : update (Gap.Release.swap S V W) i (V i) = Gap.Release.swap S V W := by
        have hv : Gap.Release.swap S V W i = V i := ite_eq_right h₀
        exact (congrArg (update (Gap.Release.swap S V W) i) hv.symm).trans (update_eq_self _ _)
      have hu : Gap.Release.swap (insert i S) V W = update (Gap.Release.swap S V W) i (W i) := by
        funext j
        by_cases e : j = i <;> simp [Gap.Release.swap,e]
      rw [hu,← single h L ht hp i (hs i),he,ih]
  have hh := ha univ
  rw [show Gap.Release.swap univ V W = W by funext i; simp [Gap.Release.swap]] at hh
  exact hh.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Exchange
end
