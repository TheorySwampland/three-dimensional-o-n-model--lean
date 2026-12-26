module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Slice.Count

/-! A segment short enough for the last order keeps the survival of a table within a fixed
factor, even with repeated slots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Slice

open Finset Endpoint

variable {V : Type} [DecidableEq V] {K m J k l : ℕ} {site : Fin K → V}

theorem life_lower (x : V) (hm : count site x K = m)
    (hc : ∀ u ∈ last site, k ≤ u.val → l ≤ u.val) :
    (1 - ((l-k:ℕ):ℝ) / m) * life site m x k ≤ life site m x l := by
  by_cases ha : count site x k < m
  · have hb := remains hm ha hc
    have h₁ : (count site x l : ℝ) ≤ count site x k + ((l-k:ℕ):ℝ) := by
      exact_mod_cast count_between site x k l
    have h₂ : life site m x k - life site m x l ≤ ((l-k:ℕ):ℝ) / (2*m) := by
      rw [life,life,ite_eq_left ha,ite_eq_left hb,sub_sub_sub_cancel_left,← sub_div]
      exact div_le_div_of_nonneg_right (sub_le_iff_le_add'.mpr h₁) (by positivity)
    have h₃ := mul_le_mul_of_nonneg_left (half_le_life ha)
      (by positivity : 0 ≤ ((l-k:ℕ):ℝ) / m)
    rw [show ((l-k:ℕ):ℝ) / (2*m) = ((l-k:ℕ):ℝ) / m * (1/2) by ring] at h₂
    linarith only [h₂,h₃]
  · rw [life,ite_eq_right ha,mul_zero]
    exact life_nonneg _ _

theorem alive_short (x : Fin J → V) (hm : ∀ y, count site y K = m) (hJ : 0 < J)
    (hm' : 0 < m) (h : l - k ≤ m / (2*J))
    (hc : ∀ u ∈ last site, k ≤ u.val → l ≤ u.val) :
    alive site m x k ≤ 4 * alive site m x l := by
  let d := ((l-k:ℕ):ℝ)/m
  have hd : 0 ≤ d := by unfold d; positivity
  have h₀ : (J:ℝ) * d ≤ 1/2 := by
    have h₁ : ((l-k:ℕ):ℝ) * (2*J) ≤ m := by
      exact_mod_cast (Nat.le_div_iff_mul_le (by positivity : 0 < 2*J)).mp h
    unfold d
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < (m:ℝ))]
    linarith
  have h₁ : d ≤ 1/2 := (le_mul_of_one_le_left hd (by exact_mod_cast hJ : 1 ≤ (J:ℝ))).trans h₀
  have h₂ : 1/2 ≤ (1-d)^J := by
    have hu := one_add_mul_le_pow (a := -d) (by linarith) J
    rw [← sub_eq_add_neg] at hu
    linarith
  have h₃ : (1-d)^J * alive site m x k ≤ alive site m x l := by
    have e : ∏ _ : Fin J, (1-d) = (1-d)^J := by simp
    rw [← e,alive,alive,← prod_mul_distrib]
    exact prod_le_prod₀ (fun a _ => mul_nonneg (by linarith) (life_nonneg _ _))
      (fun a _ => life_lower _ (hm _) hc)
  linarith only [h₃,mul_le_mul_of_nonneg_right h₂ (alive_nonneg (site := site) (m := m) x k),
    alive_nonneg (site := site) (m := m) x l]

/-- The top-order comparison holds on every refinement of the fine cuts. -/
theorem fine_survival {M : Mesh K} (hm : ∀ y, count site y K = m) (hJ : 0 < J)
    (hm' : 2*J ≤ m) (h : fine site m J ⊆ M.cut) (i : M.Index) (k : Fin K)
    (hk : i.val ≤ k.val) (hl : k.val < M.next i) (x : Fin J → V) :
    alive site m x (k.val+1) ≤ 4 * alive site m x (M.next i) := by
  have h₁ := grid_short (Nat.div_pos hm' (by omega)) (Subset.trans (subset_union_left) h) i
  refine alive_short x hm hJ (by omega) (by omega) (fun u hu hku => ?_)
  exact M.upper i (hk.trans_lt hku) (h (mem_union_right _ (mem_image_of_mem Fin.val hu)))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Slice
end
