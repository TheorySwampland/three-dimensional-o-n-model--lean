module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action.Site

/-! Combine disjoint families of input slots through one physical multilinear assembly, keeping the exact finite union of slots. -/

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

variable {J : Type} [Fintype J] [DecidableEq J] {E : J → Type} [∀ j, MeasurableSpace (E j)]
    {R : J → Finset I} {p : ∀ j, (∀ i, N (P i)) → N (E j)}

theorem stack
    (L : ContinuousMultilinearMap ℝ (fun j => N (E j)) (N U))
    (hL : ∀ T : N U →L[ℝ] ℝ, Tested T → ∀ x j, Tested (T.comp (L.toContinuousLinearMap x j)))
    (hp : ∀ j, Uses (R j) (p j)) (hd : ∀ j k, j ≠ k → Disjoint (R j) (R k)) :
    Uses (univ.biUnion R) (fun x => L (fun j => p j x)) := by
  constructor
  · intro x y he
    exact congrArg L (funext fun j => (hp j).only x y
      (fun i hi => he _ (mem_biUnion.mpr ⟨j,mem_univ _,hi⟩)))
  intro x i hi T ht
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp hi
  let w := fun k => p k x
  have e (z : N (P i)) :
      (fun k => p k (update x i z)) = update w j (p j (update x i z)) := by
    funext k
    by_cases hk : k = j
    · subst k; rw [update_self]
    rw [update_of_ne hk]
    exact (hp k).off (disjoint_left.mp (hd j k (Ne.symm hk)) hj) x z
  obtain ⟨q,hq⟩ := (hp j).test x i hj _ (hL T ht w j)
  refine ⟨q,fun z => ?_⟩
  exact (congrArg (fun v => T (L v)) (e z)).trans (hq z)

theorem singleton (e : J → I) (he : Function.Injective e)
    (hp : ∀ j, Uses {e j} (p j))
    (L : ContinuousMultilinearMap ℝ (fun j => N (E j)) (N U))
    (hL : ∀ T : N U →L[ℝ] ℝ, Tested T → ∀ x j, Tested (T.comp (L.toContinuousLinearMap x j))) :
    Uses (univ.image e) (fun x => L (fun j => p j x)) := by
  have hs : univ.biUnion (fun j => ({e j} : Finset I)) = univ.image e := by
    ext i
    simp only [mem_biUnion,mem_univ,true_and,mem_singleton,mem_image]
    exact exists_congr fun _ => eq_comm
  rw [← hs]
  exact stack L hL hp fun j k h => disjoint_left.mpr fun i hi hk =>
    h (he ((mem_singleton.mp hi).symm.trans (mem_singleton.mp hk)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action
end
