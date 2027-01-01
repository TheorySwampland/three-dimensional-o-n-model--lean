module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Box.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Box.Prediction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Packing

/-! Update all child interiors in the actual free state while keeping one signed magnetic observation. The cost is independent of the observation's support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom

open MeasureTheory StatisticalMechanics NonGaussian Stress.Fixed Stress.Fixed.Construction

open Network.Box

local notation "Ω" => SpinConfiguration 2

theorem observed_product :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {ν : ProbabilityMeasure Ω}, IsFreeBoundaryState betaChi ν →
      ∀ {ι : Type*} [DecidableEq ι] (I : Finset ι) (o : ι → Site) (r : ι → ℕ),
        (∀ i ∈ I, 1 ≤ r i) →
        (I : Set ι).PairwiseDisjoint (fun i => move (o i) (box (4 * r i))) →
        ∀ X : ι → Ω → ℝ,
          (∀ i ∈ I, IsBoundedObservable (X i)) →
          (∀ i ∈ I, DependsOn (X i) (box (r i) : Set Site)) →
          ∀ Y : Ω → ℝ, Measurable Y → (∀ σ, |Y σ| ≤ 1) →
          ∀ S : Set Site, DependsOn Y S →
          (∀ i ∈ I, Disjoint S (move (o i) (box (r i - 1)) : Set Site)) →
          |∫ σ, (∏ i ∈ I, X i (QFTInfra.Lattice.MaximalCorrelation.translate (o i) σ)) * Y σ ∂ν.toMeasure| ≤
            C ^ I.card * ∏ i ∈ I, prediction (X i) (r i) := by
  obtain ⟨C, hC, hbound⟩ := measurable_law
  refine ⟨C, hC, fun {ν} hν {ι} _ I o r hr hd X hb hs Z hm hz S ht hu => ?_⟩
  let A (i : ι) := move (o i) (box (r i))
  let D (i : ι) := move (o i) (box (r i - 1))
  let P := I.biUnion D
  let f (i : ι) : Ω → ℝ := X i ∘ QFTInfra.Lattice.MaximalCorrelation.translate (o i)
  let Y (i : ι) := gibbsAverage (box (r i - 1)) (X i)
  let g (i : ι) : Ω → ℝ := Y i ∘ QFTInfra.Lattice.MaximalCorrelation.translate (o i)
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
  have hZ : IsBoundedObservable Z :=
    ⟨hm,1,fun σ => (Real.norm_eq_abs _).trans_le (hz σ)⟩
  have hfix (σ η) : Z (fillRegion P σ η) = Z σ := by
    refine ht (fun x hx => ?_)
    have hn : x ∉ P := by
      intro h
      obtain ⟨i,hi,hx'⟩ := Finset.mem_biUnion.mp h
      exact Set.disjoint_left.mp (hu i hi) hx hx'
    rw [fillRegion,dite_eq_right hn]
  change |∫ σ, (∏ i ∈ I, f i σ) * Z σ ∂ν.toMeasure| ≤ _
  rw [← integral_gibbsAverage_mul hv (bounded_product I hf) hZ hfix,he,
    integral_gibbsAverage_mul hv (bounded_product I hg) hZ hfix]
  refine abs_integral_le_integral_abs.trans (le_trans (b := ∫ σ, |∏ i ∈ I, g i σ| ∂ν.toMeasure) ?_ ?_)
  · refine integral_mono (((bounded_product I hg).mul hZ).integrable ν).abs
      ((bounded_product I hg).integrable ν).abs (fun σ => ?_)
    change |(∏ i ∈ I, g i σ) * Z σ| ≤ |∏ i ∈ I, g i σ|
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hz σ)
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom
end
