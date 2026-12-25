module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Low.Subset

/-! A fixed pairing of opposite signs contributes a strictly positive lower bound for
any balanced ordinary word. The other terms are nonnegative. This argument needs distinct
shadows on just one axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open Tensor (point corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {n : ℕ} {p : Fin n → Space} {a : Fin 3} {c : Fin n → Bool} {s : Finset (Fin n)}

/-- A balanced nonempty set has a pair whose removal leaves it balanced. -/
theorem balanced_erase (hs : s.Nonempty)
    (hc : (s.filter fun k => c k = true).card = (s.filter fun k => c k = false).card) :
    ∃ u ∈ s, ∃ v ∈ s.erase u, c u = true ∧ c v = false ∧
      (((s.erase u).erase v).filter fun k => c k = true).card =
        (((s.erase u).erase v).filter fun k => c k = false).card := by
  have h1 := Finset.card_filter_add_card_filter_not (s := s) fun k => c k = true
  simp only [Bool.not_eq_true] at h1
  have h2 := Finset.card_pos.mpr hs
  obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0 < (s.filter fun k => c k = true).card by omega)
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < (s.filter fun k => c k = false).card by omega)
  have hu' := Finset.mem_filter.mp hu
  have hv' := Finset.mem_filter.mp hv
  have hvu : v ≠ u := by
    rintro rfl
    simp [hu'.2] at hv'
  refine ⟨u,hu'.1,v,Finset.mem_erase.mpr ⟨hvu,hv'.1⟩,hu'.2,hv'.2,?_⟩
  have h3 : u ∉ s.filter fun k => c k = false := by simp [hu'.2]
  have h4 : v ∉ (s.filter fun k => c k = true).erase u := by simp [hv'.2]
  simp only [Finset.filter_erase,Finset.erase_eq_of_notMem h3,Finset.erase_eq_of_notMem h4,
    Finset.card_erase_of_mem hu,Finset.card_erase_of_mem hv,hc]

/-- At any fixed positions with separated shadows the mean of a balanced word is bounded
below by a number depending only on the count and the size of the box. -/
theorem plain_margin (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν)
    (ha : ∀ k k', k ≠ k' → p k a ≠ p k' a)
    {L : ℝ} (hL : 0 < L) (hp : ∀ k, ‖p k‖ < L)
    (hc : (s.filter fun k => c k = true).card = (s.filter fun k => c k = false).card) :
    ∀ᶠ R in atTop, (4 * L)⁻¹ ^ (s.card / 2) ≤ read i j ν (plain c p s) R := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact .of_forall fun R => by simp [plain,read_nil]
    obtain ⟨u,hu,v,hv,hcu,hcv,hc'⟩ := balanced_erase hs hc
    let r := (4 * L)⁻¹ ^ (((s.erase u).erase v).card / 2)
    have hr : 0 < r := by positivity
    have hr' := ih _ ((Finset.erase_subset _ _).trans_ssubset (Finset.erase_ssubset hu)) hc'
    have huv : p u ≠ p v := fun he => ha u v (Finset.ne_of_mem_erase hv).symm (by rw [he])
    have hg : 0 < ‖p u - p v‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr huv))
    have ht := plain_rule h hij hf ha (Finset.notMem_erase u s) c
    rw [Finset.insert_erase hu] at ht
    have hpow : s.card / 2 = ((s.erase u).erase v).card / 2 + 1 := by
      have hm := Finset.card_pos.mpr (show (s.erase u).Nonempty from ⟨v,hv⟩)
      rw [Finset.card_erase_of_mem hv,Finset.card_erase_of_mem hu]
      rw [Finset.card_erase_of_mem hu] at hm
      omega
    have hkernel : (4 * L)⁻¹ ≤ ‖p u - p v‖⁻¹ / 2 := by
      have hn := norm_pos_iff.mpr (sub_ne_zero.mpr huv)
      field_simp
      linarith [norm_sub_le (p u) (p v),hp u,hp v]
    rw [hpow,pow_succ']
    filter_upwards [hr',ht.eventually_const_lt (neg_neg_of_pos (half_pos (mul_pos hg hr)))]
      with R hR h1
    have h2 : ‖p u - p v‖⁻¹ * r ≤
        ∑ w ∈ s.erase u, ‖p u - p w‖⁻¹ *
          (if c u = !c w then read i j ν (plain c p ((s.erase u).erase w)) R else 0) := by
      refine le_trans ?_ (Finset.single_le_sum (fun w _ => ?_) hv)
      · simp only [hcu,hcv,Bool.not_false,ite_true]
        exact mul_le_mul_of_nonneg_left hR hg.le
      · refine mul_nonneg (by positivity) ?_
        split_ifs
        · exact plain_nonneg h hij _
        · exact le_rfl
    refine (mul_le_mul_of_nonneg_right hkernel hr.le).trans ?_
    linarith

/-- At any fixed positions with separated shadows the mean of a balanced word is bounded
below for all sufficiently large radii. -/
theorem plain_positive (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν)
    (ha : ∀ k k', k ≠ k' → p k a ≠ p k' a)
    (hc : (s.filter fun k => c k = true).card = (s.filter fun k => c k = false).card) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ R in atTop, r ≤ read i j ν (plain c p s) R := by
  exact ⟨(4 * (‖p‖ + 1))⁻¹ ^ (s.card / 2),by positivity,plain_margin h hij hf ha (L := ‖p‖ + 1) (by positivity)
    (fun k => (norm_le_pi_norm p k).trans_lt (lt_add_one _)) hc⟩

/-- An even number of sites admits balanced signs. -/
theorem balanced_exists (hn : Even n) :
    ∃ c : Fin n → Bool, (Finset.univ.filter fun k => c k = true).card =
      (Finset.univ.filter fun k => c k = false).card := by
  obtain ⟨m,hm⟩ := hn
  obtain ⟨s,_,hs⟩ := Finset.exists_subset_card_eq
    (show m ≤ (Finset.univ : Finset (Fin n)).card by simp; omega)
  let c := fun k => decide (k ∈ s)
  have h1 : (Finset.univ.filter fun k => c k = true).card = m := by
    simp only [c,decide_eq_true_eq,Finset.filter_mem_eq_inter,Finset.univ_inter,hs]
  have h2 := Finset.card_filter_add_card_filter_not (s := Finset.univ) fun k => c k = true
  simp only [Bool.not_eq_true,h1,Finset.card_univ,Fintype.card_fin] at h2
  exact ⟨c,by omega⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
