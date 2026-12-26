module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap.Moving

/-! Combining pieces of a segment without increasing their number in the final
statement. Positive matrices permit a cover with overlaps for the losses as well. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap

open Finset Matrix MeasureTheory Report Schatten


variable {n ι : Type} [Fintype n] [Fintype ι] {u : ι → Finset ℕ} {s : Finset ℕ}

theorem sum_cover {F : ℕ → Matrix n n ℝ} (hf : ∀ k, (F k).PosSemidef)
    (h : ∀ k ∈ s, ∃ i, k ∈ u i) :
    Below (∑ k ∈ s, F k) (∑ i, ∑ k ∈ u i, F k) := by
  have h₁ := posSemidef_sum s fun k _ => hf k
  have h₂ := posSemidef_sum univ fun i _ => posSemidef_sum (u i) fun k _ => hf k
  refine (below_iff h₁.isHermitian h₂.isHermitian).mpr fun x => ?_
  simp only [sum_mulVec,dotProduct_sum]
  let g (k : ℕ) := x ⬝ᵥ F k *ᵥ x
  have hg (k) : 0 ≤ g k := (Schatten.posSemidef_iff.mp (hf k)).2 x
  calc
    _ ≤ ∑ k ∈ s, ∑ i, if k ∈ u i then g k else 0 := by
      refine sum_le_sum fun k hk => ?_
      obtain ⟨i,hi⟩ := h k hk
      refine le_trans ?_ (single_le_sum (f := fun i => if k ∈ u i then g k else 0)
        (fun i _ => ite_nonneg (hg k) le_rfl) (mem_univ i))
      rw [ite_eq_left hi]
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun i _ => ?_
      rw [← sum_filter]
      exact sum_le_sum_of_subset_of_nonneg (fun k hk => (mem_filter.mp hk).2) fun k _ _ => hg k

theorem count_sq (ι : Type) [Fintype ι] (b : ℝ) :
    (Fintype.card ι:ℝ)*b^2 ≤ (Fintype.card ι*b)^2 := by
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h | h
  · simp [h]
  exact le_self_pow₀ (by exact_mod_cast h) (by decide)

namespace Trial

variable {N : ℕ+} {S : Finset Site} {K r : ℕ} (T : Trial N S K r)
    [DecidableEq n] {ξ : Record K} {X : ℕ → n → SpinConfiguration N → ℝ} {a : ℝ}

theorem current_empty (ξ : Record K) (X : ℕ → n → SpinConfiguration N → ℝ) (a : ℝ) :
    T.Current ξ ∅ X a := by
  refine ⟨0,PosSemidef.zero,?_,by simp⟩
  rw [Schatten.norm_zero (by norm_num)]
  exact sq_nonneg _

theorem cost_empty (ξ : Record K) (X : ℕ → n → SpinConfiguration N → ℝ) (a : ℝ) :
    T.Cost ξ ∅ X a := by
  rw [Cost,sum_empty,Schatten.norm_zero (by norm_num)]
  exact sq_nonneg _

theorem current_cover (h : ∀ k ∈ s, ∃ i, k ∈ u i) (hc : ∀ i, T.Current ξ (u i) X a) :
    T.Current ξ s X (Fintype.card ι * a) := by
  choose C hC hn hs using hc
  refine ⟨∑ i, C i,posSemidef_sum _ fun i _ => hC i,?_,fun k hk => ?_⟩
  · refine (norm_sum_le (by norm_num) _ _).trans ((sum_le_sum fun i _ => hn i).trans ?_)
    rw [sum_const,card_univ,nsmul_eq_mul]
    exact count_sq _ _
  obtain ⟨i,hi⟩ := h k hk
  refine (hs i k hi).trans ?_
  classical
  rw [Below,← add_sum_erase _ _ (mem_univ i),add_sub_cancel_left]
  exact posSemidef_sum _ fun i _ => hC i

theorem cost_cover (hX : ∀ k i, Ladder.Walk.Tame T.μ (X k i))
    (h : ∀ k ∈ s, ∃ i, k ∈ u i) (hc : ∀ i, T.Cost ξ (u i) X a) :
    T.Cost ξ s X (Fintype.card ι * a) := by
  have hp (k) : (T.lostAt k ξ (X k)).PosSemidef :=
    frame_pos T.reg (T.loss_int k) (T.loss_pos k) (hX k) _ _
  unfold Cost at *
  refine (norm_mono (by norm_num) (posSemidef_sum s fun k _ => hp k)
    (sum_cover hp h)).trans ((norm_sum_le (by norm_num) _ _).trans
      ((sum_le_sum fun i _ => hc i).trans ?_))
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact count_sq _ _

end Trial

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap
end
