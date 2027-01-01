module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Spatial.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Add

/-! Every tested reading depending only on the marked node set
descends through a product one slot at a time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Spatial

open Network Network.Flow Finset Function
open Slot (Local Mass point Room)
open Letter.Period.Magnetic
open Placement (Layout)
open Gap.Physical (located_iff)
open Turn (Same)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u γ : ℝ} {η : Wide} {k : ℕ}
    (h : Room F u η γ) (L : Layout F u u k)
    {T : Mass F u →L[ℝ] ℝ} (ht : Initial.Tested T) (hp : Gap.Fan.Permutes η T)

def observe (T : Mass F u →L[ℝ] ℝ) (V : Fin k → Mass F u) :=
  T (L.product η h.fit.one h.upper V)

include ht in
theorem separate : Initial.Separate (observe h L T) := by
  obtain ⟨f,hf⟩ := ht
  intro V i
  simp only [observe,hf]
  exact Initial.product_tested _ _ _ _ V i f

include ht hp in
theorem single (i : Fin k) {x y : Mass F u} (hs : Same η x y) (V : Fin k → Mass F u) :
    observe h L T (update V i x) = observe h L T (update V i y) := by
  refine Initial.Place.mixed η i x y (separate h L ht) (separate h L ht) (fun w => ?_) V
  let f := T.comp ((L.product η h.fit.one h.upper).toContinuousLinearMap (point η ∘ w) i)
  have he (z : Local F u) : f (point η z) =
      T (point η (L.assemble (update w i z))) := by
    have hw : update (point η ∘ w) i (point η z) = point η ∘ update w i z := by
      funext j
      by_cases hj : j = i <;> simp [hj]
    change T (L.product η h.fit.one h.upper (update (point η ∘ w) i (point η z))) = _
    rw [hw,Function.comp_def,L.product_point]
  refine hs f (separate h L ht (point η ∘ w) i) ?_
  intro a b hab
  rw [he,he]
  apply hp
  ext z
  rw [located_iff,located_iff]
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Spatial
end
