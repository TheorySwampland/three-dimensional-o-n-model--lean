module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Box.Prediction.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Box.Prediction.Markov
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Shift
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Wall
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Packing

/-! Combine predictions supported on separated children of a finite parent box. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Box

open MeasureTheory StatisticalMechanics Stress.Fixed Stress.Fixed.Construction

local notation "Ω" => SpinConfiguration 2

/-- Each child can first be resampled to its wall. The cost of merging
the children is one uniform factor per child, under the original parent
prediction. -/
theorem prediction_product :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {ι : Type*} [DecidableEq ι] (I : Finset ι)
      (o : ι → Site) (r : ι → ℕ) {R : ℕ}, 0 < R →
      (∀ i ∈ I, 1 ≤ r i) →
      (I : Set ι).PairwiseDisjoint (fun i => move (o i) (box (4 * r i))) →
      (∀ i ∈ I, move (o i) (box (4 * r i)) ⊆ box (R - 1)) →
      ∀ X : ι → Ω → ℝ,
        (∀ i ∈ I, IsBoundedObservable (X i)) →
        (∀ i ∈ I, DependsOn (X i) (box (r i) : Set Site)) →
        prediction (fun σ => ∏ i ∈ I, X i (shift (o i) σ)) R ≤
          C ^ I.card * ∏ i ∈ I, prediction (X i) (r i) := by
  obtain ⟨C, hC, hbound⟩ := predicted_product
  refine ⟨C, hC, fun {ι} _ I o r {R} hR hr hd hP X hb hs => ?_⟩
  let A (i : ι) := move (o i) (box (r i))
  let D (i : ι) := move (o i) (box (r i - 1))
  let f (i : ι) : Ω → ℝ := X i ∘ shift (o i)
  let Y (i : ι) := gibbsAverage (box (r i - 1)) (X i)
  let g (i : ι) : Ω → ℝ := Y i ∘ shift (o i)
  have hA (i : ι) : A i ⊆ move (o i) (box (4 * r i)) :=
    move_box_mono _ (by omega)
  have hD (i : ι) : D i ⊆ A i := move_box_mono _ (Nat.sub_le _ _)
  have hN (i : ι) (hi : i ∈ I) : neighborhood (D i) ⊆ A i :=
    (PhaseDiagram.XY.Current.Packing.neighborhood_move_subset _ _).trans
      (Finset.map_subset_map.mpr ((Critical.Activation.neighborhood_box _).trans
        (Critical.Cut.box_subset (by have := hr i hi; omega))))
  have hdis : (I : Set ι).PairwiseDisjoint A :=
    fun i hi j hj hij => (hd hi hj hij).mono (hA i) (hA j)
  have hf (i : ι) (hi : i ∈ I) : IsBoundedObservable (f i) := (hb i hi).translate _
  have hy (i : ι) (hi : i ∈ I) : IsBoundedObservable (Y i) := (hb i hi).gibbsAverage _
  have hg (i : ι) (hi : i ∈ I) : IsBoundedObservable (g i) := (hy i hi).translate _
  have he := parent_average I A D hdis (fun i _ => hD i) hN
    (fun i hi => (hD i).trans ((hA i).trans (hP i hi))) hf
    (fun i hi => shift_dependsOn (hs i hi) (o i))
  have he' : (fun σ => ∏ i ∈ I, gibbsAverage (D i) (f i) σ) =
      fun σ => ∏ i ∈ I, g i σ := by
    funext σ
    exact Finset.prod_congr rfl fun i hi =>
      (congrFun (gibbsAverage_shift (hb i hi).1 (o i) (box (r i - 1))) σ).symm
  rw [he'] at he
  have hp : prediction (fun σ => ∏ i ∈ I, f i σ) R =
      prediction (fun σ => ∏ i ∈ I, g i σ) R := by
    rw [prediction_wall (bounded_product I hf).1, prediction_wall (bounded_product I hg).1, he]
  change prediction (fun σ => ∏ i ∈ I, f i σ) R ≤ _
  rw [hp]
  refine (hbound I o r hR hr hd
    (fun i hi => (hP i hi).trans (Critical.Cut.box_subset (by omega))) g hg ?_).trans_eq ?_
  · intro i hi
    exact shift_dependsOn
      ((wall_dependsOn (hr i hi) (hb i hi).1 (hs i hi)).mono
        (Finset.coe_subset.mpr Finset.sdiff_subset)) _
  · refine congrArg (C ^ I.card * ·) (Finset.prod_congr rfl fun i hi => ?_)
    rw [prediction_wall (hb i hi).1]
    exact WallGate.shifted_integral (hy i hi).1.abs (o i) (box (4 * r i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Box
