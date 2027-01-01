module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action.Site

/-! Equality on the atoms of every used slot implies equality on arbitrary signed normal measures in those slots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action

open Finset Network Network.Flow
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Function (update update_self update_of_ne update_eq_self)
open Calibration
open scoped Classical

variable {I : Type} [DecidableEq I] {P : I → Type} [∀ i, MeasurableSpace (P i)]
    {U V W : Type} [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace W]
    {S D : Finset I} {i : I}
    {a : (∀ j, N (P j)) → N U} {b : (∀ j, N (P j)) → N V}

set_option maxHeartbeats 900000

variable (base : ∀ i, P i) (put : ∀ i, P i → N (P i))
    (hp : ∀ i, ∀ f g : N (P i) → ℝ, Tested f → Tested g →
      (∀ w, f (put i w) = g (put i w)) → f = g)

include base hp in
theorem read (ha : Uses S a) (hb : Uses S b)
    {T : N U →L[ℝ] ℝ} {T' : N V →L[ℝ] ℝ} (hT : Tested T) (hT' : Tested T')
    (he : ∀ x : ∀ i, P i,
      T (a (fun i => put i (x i))) = T' (b (fun i => put i (x i))))
    (x : ∀ i, N (P i)) : T (a x) = T' (b x) := by
  have hu (R : Finset I) (hr : R ⊆ S) (y : ∀ i, N (P i))
      (hy : ∀ i ∈ S, i ∉ R → ∃ w, y i = put i w) :
      T (a y) = T' (b y) := by
    induction R using Finset.induction_on generalizing y with
    | empty =>
      have hh : ∀ i, ∃ w, i ∈ S → y i = put i w := by
        intro i
        by_cases hi : i ∈ S
        · obtain ⟨w,hw⟩ := hy i hi (notMem_empty _)
          exact ⟨w,fun _ => hw⟩
        exact ⟨base i,fun h => (hi h).elim⟩
      choose z hz using hh
      rw [ha.only y (fun i => put i (z i)) hz,hb.only y (fun i => put i (z i)) hz]
      exact he z
    | @insert i R hi ih =>
      have h := hr (mem_insert_self i R)
      have ht := hp i _ _ (ha.test y i h T hT) (hb.test y i h T' hT')
      have hs (w : P i) : T (a (update y i (put i w))) = T' (b (update y i (put i w))) := by
        refine ih ((subset_insert _ _).trans hr) _ fun j hj hn => ?_
        by_cases hji : j = i
        · subst j; exact ⟨w,update_self ..⟩
        rw [update_of_ne hji]
        exact hy j hj (fun he => (mem_insert.mp he).elim hji hn)
      simpa only [update_eq_self] using congrFun (ht hs) (y i)
  exact hu S Subset.rfl x (fun _ hi hn => (hn hi).elim)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action
end
