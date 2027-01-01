module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Observer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Energy.Update

/-! Expose the child walls before conditioning a signed product with a bounded spectator inside the parent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator

open MeasureTheory StatisticalMechanics NonGaussian Stress.Fixed Stress.Fixed.Construction

open Network.Box

local notation "Ω" => SpinConfiguration 2

private theorem keep {P D : Finset Site} (hd : D ⊆ P)
    {f g Z : Observable} (hf : IsBoundedObservable f) (hg : IsBoundedObservable g)
    (hz : IsBoundedObservable Z) (ht : DependsOn Z (D : Set Site)ᶜ)
    (he : gibbsAverage D f = gibbsAverage D g) :
    gibbsAverage P (fun σ => Z σ * f σ) = gibbsAverage P (fun σ => Z σ * g σ) := by
  rw [← gibbsAverage_tower hd (hz.mul hf),← gibbsAverage_tower hd (hz.mul hg)]
  refine congrArg _ (funext fun σ => ?_)
  have h (X : Observable) (hx : IsBoundedObservable X) :
      gibbsAverage D (fun τ => Z τ * X τ) σ = Z σ * gibbsAverage D X σ :=
    Thermal.Infrared.Panel.White.Energy.update_mul betaChi hz.1 ht hx.1 σ
  rw [h f hf,h g hg,he]

theorem predict :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {ι : Type*} [DecidableEq ι] (I : Finset ι) (o : ι → Site) (r : ι → ℕ) {R : ℕ}, 0 < R →
        (∀ i ∈ I, 1 ≤ r i) →
        (I : Set ι).PairwiseDisjoint (fun i => move (o i) (box (4 * r i))) →
        (∀ i ∈ I, move (o i) (box (4 * r i)) ⊆ box (R-1)) →
        ∀ X : ι → Ω → ℝ,
          (∀ i ∈ I, IsBoundedObservable (X i)) →
          (∀ i ∈ I, DependsOn (X i) (box (r i) : Set Site)) →
          ∀ Y : Ω → ℝ, Measurable Y → (∀ σ, |Y σ| ≤ 1) →
          ∀ S : Set Site, DependsOn Y S →
          (∀ i ∈ I, Disjoint S (move (o i) (box (r i - 1)) : Set Site)) →
          prediction (fun σ => Y σ * ∏ i ∈ I, X i (StatisticalMechanics.shift (o i) σ)) R ≤
            C ^ I.card * ∏ i ∈ I, prediction (X i) (r i) := by
  obtain ⟨C, hC, hbound⟩ := measurable_product
  refine ⟨C, hC, fun {ι} _ I o r {R} hR hr hd hfit X hb hs Z hm hz S ht hu => ?_⟩
  let A (i : ι) := move (o i) (box (r i))
  let D (i : ι) := move (o i) (box (r i - 1))
  let P := I.biUnion D
  let f (i : ι) : Ω → ℝ := X i ∘ StatisticalMechanics.shift (o i)
  let Y (i : ι) := gibbsAverage (box (r i - 1)) (X i)
  let g (i : ι) : Ω → ℝ := Y i ∘ StatisticalMechanics.shift (o i)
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
  have hZ : IsBoundedObservable Z := ⟨hm,1,fun σ => hz σ⟩
  have hloc : DependsOn Z (P : Set Site)ᶜ := by
    apply ht.mono
    intro z h h'
    obtain ⟨i,hi,hz'⟩ := Finset.mem_biUnion.mp (show z ∈ P from h')
    exact Set.disjoint_left.mp (hu i hi) h hz'
  have hP : P ⊆ box (R-1) := Finset.biUnion_subset.mpr fun i hi =>
    (hD i).trans ((hA i).trans (hfit i hi))
  have h₁ := bounded_product I hf
  have h₂ := bounded_product I hg
  have hp : prediction (fun σ => Z σ * ∏ i ∈ I, f i σ) R =
      prediction (fun σ => Z σ * ∏ i ∈ I, g i σ) R := by
    rw [prediction_wall (hZ.mul h₁).1,prediction_wall (hZ.mul h₂).1,
      keep hP h₁ h₂ hZ hloc he]
  change prediction (fun σ => Z σ * ∏ i ∈ I, f i σ) R ≤ _
  rw [hp]
  refine (prediction_le_integral hR (hZ.mul h₂).1 ((hZ.mul h₂).integrable _)).trans ?_
  refine (integral_mono ((hZ.mul h₂).integrable (freeCube R)).abs
    (h₂.integrable (freeCube R)).abs (fun σ => ?_)).trans ?_
  · change |Z σ * (∏ i ∈ I, g i σ)| ≤ |∏ i ∈ I, g i σ|
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hz σ)
  simp only [Finset.abs_prod]
  refine (hbound I o r hr hd (fun i hi => (hfit i hi).trans (Critical.Cut.box_subset (by omega))) (fun i σ => |g i σ|) (fun i hi => (hg i hi).1.abs)
    (fun _ _ _ => abs_nonneg _) (fun i hi => (hg i hi).2) ?_).trans_eq ?_
  · intro i hi σ τ h
    exact congrArg abs (shift_dependsOn
      ((wall_dependsOn (hr i hi) (hb i hi).1 (hs i hi)).mono
        (Finset.coe_subset.mpr Finset.sdiff_subset)) (o i) h)
  · refine congrArg (C ^ I.card * ·) (Finset.prod_congr rfl fun i hi => ?_)
    rw [prediction_wall (hb i hi).1]
    exact WallGate.shifted_integral (hy i hi).1.abs (o i) (box (4 * r i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator
end
