module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Order.Upper

/-! At distinct fixed directions, an even ordinary word has the matching lower
bound in terms of exactly the same sum of Newton kernels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed

open Filter MeasureTheory
open Tensor (point corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open Selector
open Selector.Circle (skew skew_bounds look)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {n R : ℕ} {p q : Fin n → Space} {k : Fin n} {f : Fin n → Fin N → ℝ} {a : Fin 3}

theorem Context.partner_floor (H : Context i j β ν) (hn : Even n) (hp : Function.Injective p)
    (hf : ∀ l, ∑ c ∈ Finset.univ.erase i, f l c ^ 2 ≤ 1)
    (hpos : ∀ k l, k ≠ l → 0 < skew i (f k) (f l)) (k : Fin n) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ R : ℕ in atTop, ∀ l ∈ Finset.univ.erase k,
      c ≤ skew i (f k) (f l) * atPoints i j ν R f p ((Finset.univ.erase k).erase l) ∅ := by
  have h1 (l : Fin n) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ R : ℕ in atTop, l ∈ Finset.univ.erase k →
      c ≤ skew i (f k) (f l) * atPoints i j ν R f p ((Finset.univ.erase k).erase l) ∅ := by
    by_cases hl : l ∈ Finset.univ.erase k
    · have he : Even ((Finset.univ.erase k).erase l).card := by
        rw [Finset.card_erase_of_mem hl,Finset.card_erase_of_mem (Finset.mem_univ k),
          Finset.card_univ,Fintype.card_fin]
        obtain ⟨m,hm⟩ := hn
        exact ⟨m-1,by omega⟩
      obtain ⟨c,hc,h2⟩ := H.tail_floor hp hf hpos he
      have h3 := hpos k l (Finset.ne_of_mem_erase hl).symm
      exact ⟨_,mul_pos h3 hc,h2.mono fun _ hr _ => mul_le_mul_of_nonneg_left hr h3.le⟩
    · exact ⟨1,one_pos,.of_forall fun _ h => (hl h).elim⟩
  choose c hc h2 using h1
  obtain ⟨d,hd,h3⟩ := exists_lower c (fun _ => True) (fun l _ => hc l)
  exact ⟨d,hd,(eventually_all.mpr h2).mono fun _ h l hl => (h3 l trivial).trans (h l hl)⟩

theorem Context.low_floor (H : Context i j β ν) (hn : 2 ≤ n) (he : Even n) (hp : Function.Injective p)
    (hf : ∀ l, ∑ c ∈ Finset.univ.erase i, f l c ^ 2 ≤ 1)
    (hpos : ∀ k l, k ≠ l → 0 < skew i (f k) (f l)) (k : Fin n) :
    ∃ c : ℝ, 0 < c ∧ ∀ (q : Fin n → Space) (a : Fin 3), Fixed k p q →
      (∀ l m, l ≠ m → q l a ≠ q m a) → ∀ᶠ R in atTop,
        c * sourceSum q k ≤ atPoints i j ν R f q Finset.univ ∅ := by
  obtain ⟨c,hc,h1⟩ := H.partner_floor he hp hf hpos k
  refine ⟨c/2,half_pos hc,fun q a hv hq => ?_⟩
  have h2 := sourceSum_pos hn hq k
  have ht := H.pull_low (f := f) (k := k) ⟨hf,by simp⟩ hq
    (Finset.empty_subset Finset.univ) (by simp) (by simp)
  filter_upwards [h1,ht.eventually_const_le (neg_neg_of_pos (mul_pos (half_pos hc) h2))] with R h3 h4
  have h5 : c * sourceSum q k ≤ Circle.pulled i j ν R f q (corners R q) Finset.univ ∅ k := by
    simp only [Circle.pulled,Finset.sdiff_empty,Finset.sum_empty,mul_zero,add_zero,sourceSum]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),sub_self,norm_zero,inv_zero,zero_add,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun l hl => ?_
    rw [mul_right_comm (skew _ _ _)]
    have h6 : k ∉ (Finset.univ.erase k).erase l :=
      fun h => Finset.notMem_erase k Finset.univ (Finset.mem_of_mem_erase h)
    exact mul_le_mul_of_nonneg_right (by
      have ht' := h3 l hl
      rw [← hv.word h6 (Finset.empty_subset _)] at ht'
      exact ht') (by positivity)
  change -(c / 2 * sourceSum q k) ≤ atPoints i j ν R f q Finset.univ ∅ -
    Circle.pulled i j ν R f q (corners R q) Finset.univ ∅ k at h4
  linarith


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed
end
