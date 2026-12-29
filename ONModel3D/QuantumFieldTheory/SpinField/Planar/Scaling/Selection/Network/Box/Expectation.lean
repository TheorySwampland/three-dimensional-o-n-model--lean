module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Box.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Box.Prediction
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Wall
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Packing

/-! The infinite-volume expectation of a separated product is controlled
by the individual free predictions on the child walls. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Box

open MeasureTheory StatisticalMechanics NonGaussian Stress.Fixed Stress.Fixed.Construction

local notation "Ω" => SpinConfiguration 2

/-- The DLR identity first updates each child interior, preserving the
signed product. The bound then uses the absolute wall readings. -/
theorem expectation_product :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {ν : ProbabilityMeasure Ω}, IsFreeBoundaryState betaChi ν →
      ∀ {ι : Type*} [DecidableEq ι] (I : Finset ι) (o : ι → Site) (r : ι → ℕ),
        (∀ i ∈ I, 1 ≤ r i) →
        (I : Set ι).PairwiseDisjoint (fun i => move (o i) (box (4 * r i))) →
        ∀ X : ι → Ω → ℝ,
          (∀ i ∈ I, IsBoundedObservable (X i)) →
          (∀ i ∈ I, DependsOn (X i) (box (r i) : Set Site)) →
          |∫ σ, ∏ i ∈ I, X i (shift (o i) σ) ∂ν.toMeasure| ≤
            C ^ I.card * ∏ i ∈ I, prediction (X i) (r i) := by
  obtain ⟨C, hC, hbound⟩ := measurable_law
  refine ⟨C, hC, fun {ν} hν {ι} _ I o r hr hd X hb hs => ?_⟩
  let A (i : ι) := move (o i) (box (r i))
  let D (i : ι) := move (o i) (box (r i - 1))
  let P := I.biUnion D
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
  have he := parent_average I A D (P := P) hdis (fun i _ => hD i) hN
    (fun i hi _ hz => Finset.mem_biUnion.mpr ⟨i, hi, hz⟩) hf
    (fun i hi => shift_dependsOn (hs i hi) (o i))
  have he' : (fun σ => ∏ i ∈ I, gibbsAverage (D i) (f i) σ) =
      fun σ => ∏ i ∈ I, g i σ := by
    funext σ
    exact Finset.prod_congr rfl fun i hi =>
      (congrFun (gibbsAverage_shift (hb i hi).1 (o i) (box (r i - 1))) σ).symm
  rw [he'] at he
  have hv := free_isGibbs hν
  have hdf := integral_update_of_gibbs hv P ((bounded_product I hf).integrable ν)
  have hdg := integral_update_of_gibbs hv P ((bounded_product I hg).integrable ν)
  have hp : (∫ σ, ∏ i ∈ I, f i σ ∂ν.toMeasure) = ∫ σ, ∏ i ∈ I, g i σ ∂ν.toMeasure := by
    refine hdf.trans ((congrArg (fun k : Ω → ℝ => ∫ σ, k σ ∂ν.toMeasure) he).trans hdg.symm)
  change |∫ σ, ∏ i ∈ I, f i σ ∂ν.toMeasure| ≤ _
  rw [hp]
  refine abs_integral_le_integral_abs.trans ?_
  simp only [Finset.abs_prod]
  refine (hbound hν I o r hr hd (fun i σ => |g i σ|) (fun i hi => (hg i hi).1.abs)
    (fun _ _ _ => abs_nonneg _) (fun i hi => (hg i hi).2) ?_).trans_eq ?_
  · intro i hi σ τ h
    exact congrArg abs (shift_dependsOn
      ((wall_dependsOn (hr i hi) (hb i hi).1 (hs i hi)).mono
        (Finset.coe_subset.mpr Finset.sdiff_subset)) (o i) h)
  · refine congrArg (C ^ I.card * ·) (Finset.prod_congr rfl fun i hi => ?_)
    rw [prediction_wall (hb i hi).1]
    exact WallGate.shifted_integral (hy i hi).1.abs (o i) (box (4 * r i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Box
