module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Identity

/-! End of a layer of the simultaneous merging. The labels whose chosen
layer has been reached are joined after smoothing, before any new close pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Choice

open MeasureTheory Finset Cumulant

variable {ι Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [DecidableEq ι] [Fintype ι] {W : Choice ι Ω μ} {H T : Finset ι}
  {l : ℕ} {s : State ι} {D : Dress ι Ω Unit} {A : ℝ}

/-- Remove all the shifts assigned to the current layer. -/
theorem Ready.join_many_test (V : W.Ready H A l 0 0 s D) (hg : ∀ U, (W.view U).Good)
    {Z : Ω → ℝ} (hZ : W.Probes Z)
    (hT : T ⊆ H) (a : ι → ℝ) (hc : ∀ i ∈ T, W.CanJoin l i (a i))
    (hu : ∀ i ∈ T, (∃ C ∈ s.blocks, some i ∈ C) ∧ s.time i = l ∧ D.filter i = W.base.kernel l) :
    ∃ D', W.Ready (H \ T) ((∏ i ∈ T, a i) * A) l 0 0 s D' ∧
      W.assess Z H s D = W.assess Z (H \ T) s D' ∧ ∀ i ∉ T, D'.filter i = D.filter i := by
  induction T using Finset.induction_on with
  | empty => exact ⟨D, by simpa using V, by simp⟩
  | insert i T hi ih =>
    obtain ⟨D',V',he,hf⟩ := ih (subset_insert _ _ |>.trans hT)
      (fun k hk => hc k (mem_insert_of_mem hk)) fun k hk => hu k (mem_insert_of_mem hk)
    have hi' : i ∈ H \ T := mem_sdiff.mpr ⟨hT (mem_insert_self _ _), hi⟩
    obtain ⟨⟨C,hC,hiC⟩,ht,hk⟩ := hu i (mem_insert_self _ _)
    have hs : H \ insert i T = (H \ T).erase i := by
      ext k
      simp only [mem_sdiff, mem_insert, mem_erase]
      tauto
    rw [hs, prod_insert hi, mul_assoc]
    refine ⟨_, V'.join hi' hC hiC ht (hc i (mem_insert_self _ _)),
      he.trans (V'.join_test hg hZ hi' hC hiC ((hf i hi).trans hk) (a i)), fun k h => ?_⟩
    have h' := not_or.mp (mt mem_insert.mpr h)
    simp only [Dress.set, Function.update_of_ne h'.1, hf k h'.2]

theorem Ready.join_many (V : W.Ready H A l 0 0 s D) (hg : ∀ U, (W.view U).Good)
    (hT : T ⊆ H) (a : ι → ℝ) (hc : ∀ i ∈ T, W.CanJoin l i (a i))
    (hu : ∀ i ∈ T, (∃ C ∈ s.blocks, some i ∈ C) ∧ s.time i = l ∧ D.filter i = W.base.kernel l) :
    ∃ D', W.Ready (H \ T) ((∏ i ∈ T, a i) * A) l 0 0 s D' ∧
      W.total H s D = W.total (H \ T) s D' ∧ ∀ i ∉ T, D'.filter i = D.filter i :=
  V.join_many_test hg (own hg) hT a hc hu

/-- One layer of updates and junctions, including the new budget and the
comparison of the signed values. -/
theorem Ready.layer_test (V : W.Ready H A l 2 2 s D) (hg : ∀ U, (W.view U).Good)
    {Z : Ω → ℝ} (hZ : W.Probes Z)
    (ha : 0 ≤ A) (hl : 1 ≤ l) (hl' : l ≤ W.base.last)
    (hf : ∀ i, State.Free W.base.frame l s i → W.Free H l s i)
    (hT : T ⊆ H) (a : ι → ℝ) (hc : ∀ i ∈ T, W.CanJoin l i (a i))
    (ht : ∀ i ∈ T, State.Free W.base.frame l s i) :
    ∃ D', W.Ready (H \ T) ((∏ i ∈ T, a i) * A) l 0 0 (s.update W.base.frame l) D' ∧
      |W.assess Z H s D - W.assess Z (H \ T) (s.update W.base.frame l) D'| ≤
        W.base.label * W.cost H A l (W.base.weight s) := by
  classical
  obtain ⟨D',V',hD,hb⟩ := V.update_test hg hZ ha hl hl' hf
  have hu (i : ι) (hi : i ∈ T) :
      (∃ C ∈ (s.update W.base.frame l).blocks, some i ∈ C) ∧
        (s.update W.base.frame l).time i = l ∧ D'.filter i = W.base.kernel l := by
    have h := ht i hi
    obtain ⟨C,hC,hiC,-⟩ := ht i hi
    exact ⟨⟨C,hC,hiC⟩, by simp [State.update, h], hD i h⟩
  obtain ⟨D'',V'',he,-⟩ := V'.join_many_test hg hZ hT a hc hu
  exact ⟨D'',V'',by rw [← he]; exact hb⟩

theorem Ready.layer (V : W.Ready H A l 2 2 s D) (hg : ∀ U, (W.view U).Good)
    (ha : 0 ≤ A) (hl : 1 ≤ l) (hl' : l ≤ W.base.last)
    (hf : ∀ i, State.Free W.base.frame l s i → W.Free H l s i)
    (hT : T ⊆ H) (a : ι → ℝ) (hc : ∀ i ∈ T, W.CanJoin l i (a i))
    (ht : ∀ i ∈ T, State.Free W.base.frame l s i) :
    ∃ D', W.Ready (H \ T) ((∏ i ∈ T, a i) * A) l 0 0 (s.update W.base.frame l) D' ∧
      |W.total H s D - W.total (H \ T) (s.update W.base.frame l) D'| ≤
        W.base.label * W.cost H A l (W.base.weight s) :=
  V.layer_test hg (own hg) ha hl hl' hf hT a hc ht

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Choice
end
