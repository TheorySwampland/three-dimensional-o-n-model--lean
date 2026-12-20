module

public import ONModel3D.StatisticalMechanics.Lateral.Block

/-! Disjoint window insertions in ising-ii/lateral.md, lines 16–24.
At each step the other windows contribute a continuous weight on
the complement, so the costs add in the exponential. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Lateral

open MeasureTheory Prism Prism.Spectrum

variable {N : ℕ+} {B : Finset Site} {β : ℝ} {ι : Type*}

private theorem remaining_weight (β : ℝ) (I : Finset ι) (u : ι → Block N B)
    (S : Finset Site) (hd : ∀ i ∈ I, Disjoint (u i).S S) (x : Pattern N B) :
    ∃ w : C(Pattern N (B \ S),ℝ), ∀ y : Pattern N B,
      w (cut Finset.sdiff_subset y) = ∏ i ∈ I, (u i).weight β (x,y) := by
  have hs (i : ↥I) : (u i).S ⊆ B \ S :=
    Finset.subset_sdiff.mpr ⟨(u i).sub, hd i i.property⟩
  let W (i : ↥I) : C(Pattern N (B \ S),ℝ) :=
    1 + (u i).t • (anti β (u i).a (u i).d).comp
      ⟨fun z => (cut (u i).sub x, cut (hs i) z), continuous_const.prodMk (cut (hs i)).continuous⟩
  refine ⟨∏ i ∈ I.attach, W i, fun y => ?_⟩
  rw [ContinuousMap.prod_apply]
  exact Finset.prod_attach I (fun i => (u i).weight β (x,y))

theorem packed_action (hβ : 0 ≤ β) (I : Finset ι) (u : ι → Block N B)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (u i).S (u j).S) (G : C(Pattern N B,ℝ)) :
    ∃ H : C(Pattern N B,ℝ),
      form β H H ≤ Real.exp (∑ i ∈ I, (u i).cost β) * form β G G ∧
      ∀ x : Pattern N B, (∫ y, kernel N B β x y *
        ((∏ i ∈ I, (u i).weight β (x,y)) * G y) ∂reference N B) =
        ∫ y, kernel N B β x y * H y ∂reference N B := by
  classical
  induction I using Finset.induction_on generalizing G with
  | empty => exact ⟨G, by simp, fun _ => by simp⟩
  | @insert i I hi ih =>
    have hd' : ∀ j ∈ I, ∀ l ∈ I, j ≠ l → Disjoint (u j).S (u l).S :=
      fun j hj l hl => hd j (Finset.mem_insert_of_mem hj) l (Finset.mem_insert_of_mem hl)
    obtain ⟨H, hH, he⟩ := ih hd' ((u i).apply β G)
    refine ⟨H, hH.trans ?_, fun x => ?_⟩
    · rw [Finset.sum_insert hi, Real.exp_add, mul_comm (Real.exp ((u i).cost β)), mul_assoc]
      exact mul_le_mul_of_nonneg_left ((u i).form_apply_le hβ G) (Real.exp_pos _).le
    · have hdis : ∀ j ∈ I, Disjoint (u j).S (u i).S := fun j hj =>
        hd j (Finset.mem_insert_of_mem hj) i (Finset.mem_insert_self _ _)
          (fun hji => hi (hji ▸ hj))
      obtain ⟨w, hw⟩ := remaining_weight β I u (u i).S hdis x
      have hw' := (u i).integral_weight β G x w
      simp_rw [hw] at hw'
      refine Eq.trans ?_ (hw'.trans (he x))
      apply integral_congr_ae
      filter_upwards with y
      rw [Finset.prod_insert hi, mul_comm ((u i).weight β (x,y))]

end QFTModel.ONModel3D.StatisticalMechanics.Lateral
end
