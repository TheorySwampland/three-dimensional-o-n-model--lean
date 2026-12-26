module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Join

/-! Joining an offset at an updated slot is an exact identity of signed values.
The slot occurs in just one block, even when some sites coincide. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Choice

open MeasureTheory Finset Cumulant Function

variable {ι Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [DecidableEq ι]
  {W : Choice ι Ω μ} {H U : Finset ι} {l : ℕ} {s : State ι}
  {D : Dress ι Ω Unit} {C : Finset (Option ι)} {i : ι} {A : ℝ}

theorem prod_difference [IsProbabilityMeasure μ] {B : Finset (Finset (Option ι))} (hB : Family B) (hC : C ∈ B)
    (hi : some i ∈ C) {G : Option ι → Ω → ℝ} (hG : ∀ q, Tame (G q)) {F : Ω → ℝ} (hF : Tame F) :
    (∏ T ∈ B, cum μ (update G (some i) F) T) - (∏ T ∈ B, cum μ G T) =
      ∏ T ∈ B, cum μ (update G (some i) (fun ω => F ω - G (some i) ω)) T := by
  have he (Y : Ω → ℝ) : ∏ T ∈ B, cum μ (update G (some i) Y) T =
      cum μ (update G (some i) Y) C * ∏ T ∈ B.erase C, cum μ G T := by
    rw [← mul_prod_erase B _ hC]
    refine congrArg _ (prod_congr rfl fun T hT => Tower.cum_other ?_ _)
    exact fun h' => disjoint_left.mp (hB.disjoint (mem_erase.mp hT).2 hC (mem_erase.mp hT).1) h' hi
  rw [he, he, ← mul_prod_erase B (cum μ G) hC, ← sub_mul]
  have h := cum_update_sub (μ := μ) hG hi hF (hG (some i))
  rw [update_eq_self] at h
  rw [h]

theorem readings_insert (W : Choice ι Ω μ) (U : Finset ι) (D : Dress ι Ω Unit) (i : ι) :
    W.base.readings (W.pick (insert i U) D) () =
      update (W.base.readings (W.pick U D) ()) (some i)
        (avg W.base.model.move (D.filter i) (W.other i)) := by
  funext k
  cases k with
  | none => rfl
  | some k =>
    by_cases h : k = i
    · subst k; simp [Tower.readings, Dress.eval, pick]
    · rw [update_of_ne (by simpa using h)]
      simp [Tower.readings, Dress.eval, pick, h]

variable [Fintype ι] [IsProbabilityMeasure μ]

theorem Ready.join_value (V : W.Ready H A l 0 0 s D) (hg : ∀ U, (W.view U).Good)
    (hi : i ∈ H) (hC : C ∈ s.blocks) (hiC : some i ∈ C)
    (hf : D.filter i = W.base.kernel l) (a : ℝ) :
    W.total H s D = W.total (H.erase i) s (D.set i (fun _ => W.combine l i) a 1) := by
  rw [total, total, alt_erase hi]
  refine alt_congr fun U hU => ?_
  have hn := notMem_mono hU (notMem_erase i H)
  have hs := hU.trans (erase_subset _ _)
  let G := W.base.readings (W.pick U D) ()
  let F := avg W.base.model.move (D.filter i) (W.other i)
  have ht : ∀ k, Tame (G k) := (V.valid U hs).tame (hg U) ()
  have ht' : Tame (W.base.readings (W.pick (insert i U) D) () (some i)) :=
    (V.valid _ (insert_subset hi hs)).tame (hg _) () _
  rw [readings_insert, update_self] at ht'
  have hd : W.combine l i = fun ω => F ω - G (some i) ω := by
    funext ω
    simp only [combine, G, F, Tower.readings, Dress.eval, pick, ite_eq_right hn, hf, (V.single i hi).1]
  simp only [value, Fintype.sum_unique, one_mul]
  rw [W.pick_set _ hn]
  change D.coef () * (∏ T ∈ s.blocks, cum μ (W.base.readings (W.pick (insert i U) D) ()) T) -
    D.coef () * (∏ T ∈ s.blocks, cum μ G T) = D.coef () *
      ∏ T ∈ s.blocks, cum μ (W.base.readings ((W.pick U D).set i (fun _ => W.combine l i) a 1) ()) T
  rw [← mul_sub, readings_insert, eval_set, hd]
  exact congrArg _ (prod_difference V.family hC hiC ht ht')

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Choice
end
