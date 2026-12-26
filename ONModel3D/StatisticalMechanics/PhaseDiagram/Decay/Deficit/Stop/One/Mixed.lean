module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.One.Trail

/-! The mixed remainder of the column equation keeps a factor of the raw gain, even if the
kept event uses the last report. The constant can depend on the finite order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Walk

open MeasureTheory Finset Table.Partition Table.Partition.Series
open Report (Record)

variable {A : ℝ}

theorem mixedTrail_le (hA : 1 ≤ A) (r : ℕ) :
    ∃ C, 0 < C ∧ ∀ {Ω V : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K : ℕ} (T : Walk μ K)
      {Q : V → Ω → ℝ} {v F : Ω → ℝ} {g : ℝ} (k : Fin K) (ξ : Record K), Tame μ v →
        (∀ ω, T.signal k ξ ω = T.raw k ξ ω + v ω) → (∀ ω, |T.raw k ξ ω| ≤ g) → g ≤ 1 →
        Tame μ F → (∀ ω, |F ω| ≤ 1) → (∀ x, Tame μ (Q x)) → (∀ x ω, |Q x ω| ≤ A) →
        T.mass k.val ξ ≠ 0 → T.mass (k.val+1) ξ ≠ 0 → |T.drift k ξ| ≤ 1/2 →
        ∀ (x : Fin r → V), |T.mixedTrail Q F k ξ v ⟨r,x⟩| ≤
          C * (g * (g + T.mean k.val ξ (fun ω => |v ω|))^2) := by
  obtain ⟨C,hC,h⟩ := column_observe (J := Fin r ⊕ Fin 0) Table.Partition.Pure Pair.pure_hereditary hA
  refine ⟨C,hC,fun {Ω V} _ {μ K} T {Q v F g} k ξ hv hs hg hg1 hF hF1 hQ hQA hm hm' hd x => ?_⟩
  let a : Entry V := ⟨r,x⟩
  let b := blank V
  let f : Fin r ⊕ Fin 0 → Ω → ℝ := slots Q a b
  let E := T.mean k.val ξ
  let M := moments E (fun _ => 1) f
  let N := moments E F f
  let Mu := moments E (T.raw k ξ) f
  let Mv := moments E v f
  let Nu := moments E (fun ω => T.raw k ξ ω * F ω) f
  let Nv := moments E (fun ω => v ω * F ω) f
  have hf : ∀ i, Tame μ (f i) := tame_slots a b hQ
  have hfA (i : Fin r ⊕ Fin 0) (ω : Ω) : |f i ω| ≤ A := by
    rcases i with i | i
    · exact hQA _ _
    · exact i.elim0
  have h₁ := h T k ξ (T.tame_raw k ξ) hv hs hg hg1 hF hF1 hf hfA hm hm' hd
  have h₂ : T.drift k ξ = E (T.raw k ξ) + E v := by
    rw [drift,show T.signal k ξ = _ from funext hs]
    exact ratio_add (T.density_integrable k.val ξ) (T.tame_raw k ξ) hv _
  have h₃ : moments E (T.signal k ξ) f = Mu + Mv := by
    rw [show T.signal k ξ = _ from funext hs]
    exact moments_add (T.density_integrable k.val ξ) (T.tame_raw k ξ) hv hf _
  have h₄ : moments E (fun ω => T.signal k ξ ω * F ω) f = Nu + Nv := by
    simp only [hs,add_mul]
    exact moments_add (T.density_integrable k.val ξ) ((T.tame_raw k ξ).mul hF) (hv.mul hF) hf _
  have h₅ : T.glowForm Q F k ξ a b =
      noiseTerm Table.Partition.Pure (T.drift k ξ) M (Mu+Mv) N (Nu+Nv) := by rw [← h₃,← h₄]; rfl
  have h₆ : T.reports Q k ξ a b = slope (T.drift k ξ) M (Mu+Mv) := by rw [← h₃]; rfl
  have h₇ : T.readForm Q F k.val ξ a b = corrected Table.Partition.Pure M N := rfl
  have h₈ : T.responses Q k ξ v a b = slope (E v) M Mv := rfl
  have h₉ : T.extraForm Q F k ξ v a b = additive Table.Partition.Pure (E v) M N Nv := rfl
  rw [← T.mixedForm_blank hQ hF hm]
  refine (abs_le_ell _ _).trans ?_
  change ell (T.mixedForm Q F k ξ v a b) ≤ _
  rw [mixedForm,h₅,h₆,h₇,h₈,h₉,Pair.split_correction _ h₂]
  exact h₁

theorem mixedTrail_uniform (hA : 1 ≤ A) (J : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ {Ω V : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K : ℕ} (T : Walk μ K)
      {Q : V → Ω → ℝ} {v F : Ω → ℝ} {g : ℝ} (k : Fin K) (ξ : Record K), Tame μ v →
        (∀ ω, T.signal k ξ ω = T.raw k ξ ω + v ω) → (∀ ω, |T.raw k ξ ω| ≤ g) → 0 ≤ g → g ≤ 1 →
        Tame μ F → (∀ ω, |F ω| ≤ 1) → (∀ x, Tame μ (Q x)) → (∀ x ω, |Q x ω| ≤ A) →
        T.mass k.val ξ ≠ 0 → T.mass (k.val+1) ξ ≠ 0 → |T.drift k ξ| ≤ 1/2 →
        ∀ a : Entry V, a.1 ≤ J → |T.mixedTrail Q F k ξ v a| ≤
          C * (g * (g + T.mean k.val ξ (fun ω => |v ω|))^2) := by
  choose C hC h using mixedTrail_le hA
  refine ⟨∑ i ∈ range (J+1), C i,sum_nonneg fun i _ => (hC i).le,
    fun {Ω V} _ {μ K} T {Q v F g} k ξ hv hs hg hg0 hg1 hF hF1 hQ hQA hm hm' hd a ha => ?_⟩
  exact (h _ T k ξ hv hs hg hg1 hF hF1 hQ hQA hm hm' hd a.2).trans
    (mul_le_mul_of_nonneg_right (single_le_sum (fun i _ => (hC i).le)
      (mem_range.mpr (Nat.lt_succ_of_le ha))) (by positivity))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Walk
end
