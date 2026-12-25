module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Combine.Crossing
import Mathlib.Tactic.Linarith

/-! The combination over real sequences with the scales cut where a predicate first
fails. `P a b` says that the scales from `a` to `b` are still close, and `P'` is a
weaker closeness that survives a fixed number of further scales. A failure of `P`
costs a fixed mass of `μ` against one logarithm, and one constant factor of `m` is
paid on each segment. No amplitude enters. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Combine

open Filter
open scoped Topology

/-- One fixed factor is paid for every segment. -/
theorem cost_segment {l μ : ℕ → ℝ} {P P' : ℕ → ℕ → Prop} {A L c : ℝ} {a M : ℕ} (hL : 0 ≤ L)
    (hc : 0 < c) (hμ : ∀ j, 0 ≤ μ j) (refl : ∀ i, P i i)
    (extend : ∀ i ≥ a, ∀ j ≥ i, P i j → ∀ k, i ≤ k → k ≤ j + 1 + M → P' i k)
    (long : ∀ i ≥ a, ∀ j > i, ¬ P i j → i + M ≤ j)
    (segment : ∀ i ≥ a, ∀ j > i, ¬ P i j →
      c ≤ Real.log (2 + (j - i : ℕ)) * ∑ k ∈ Finset.Ico i j, μ k)
    (cross : ∀ i ≥ a, ∀ j ≥ i + M, P' i j → l j ≤ l i + L)
    (base : ∀ j ≤ a + M, l j ≤ A) {j : ℕ} (hj : a ≤ j) :
    l j ≤ A + L * (1 + Real.log (2 + j) * (∑ k ∈ Finset.Ico a j, μ k) / c) := by
  classical
  let F (s : ℕ) : ℝ := Real.log (2 + s) * (∑ k ∈ Finset.Ico a s, μ k) / c
  have hs (i k : ℕ) : 0 ≤ ∑ l ∈ Finset.Ico i k, μ l := Finset.sum_nonneg fun l _ => hμ l
  have hlog (i : ℕ) : 0 ≤ Real.log (2 + (i : ℝ)) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) i])
  have hmono {i k : ℕ} (h : i ≤ k) : Real.log (2 + (i : ℝ)) ≤ Real.log (2 + k) :=
    Real.log_le_log (by positivity) (by linarith [(Nat.cast_le (α := ℝ)).mpr h])
  have hF {s t : ℕ} (hs' : a ≤ s) (hst : s ≤ t) : F s ≤ F t := by
    refine div_le_div_of_nonneg_right (mul_le_mul (hmono hst) ?_ (hs _ _) (hlog _)) hc.le
    rw [← Finset.sum_Ico_consecutive μ hs' hst]
    exact le_add_of_nonneg_right (hs _ _)
  let G (s : ℕ) : Prop := a ≤ s ∧ ∀ k, s ≤ k → k ≤ s + M → l k ≤ A + L * F s
  have hG : G a := ⟨le_rfl, fun k _ hk => by
    simpa [F] using base k hk⟩
  let s := Nat.findGreatest G j
  obtain ⟨has, hb⟩ : G s := Nat.findGreatest_spec hj hG
  have hsj : s ≤ j := Nat.findGreatest_le j
  have hls := hb s le_rfl (Nat.le_add_right _ _)
  by_cases hP : P s j
  · have h₁ : A + L * F s ≤ A + L * F j := by gcongr; exact hF has hsj
    change l j ≤ A + L * (1 + F j)
    rcases le_total j (s + M) with h | h
    · linarith [hb j hsj h]
    · linarith [cross s has j h (extend s has j hsj hP j hsj (by omega))]
  exfalso
  have hex : ∃ t, s < t ∧ ¬ P s t :=
    ⟨j, lt_of_le_of_ne hsj fun h => hP (h ▸ refl s), hP⟩
  let t := Nat.find hex
  obtain ⟨hst, hPt⟩ : s < t ∧ ¬ P s t := Nat.find_spec hex
  have htj : t ≤ j := Nat.find_min' hex ⟨lt_of_le_of_ne hsj fun h => hP (h ▸ refl s), hP⟩
  have hprev : P s (t - 1) := by
    by_contra hn
    rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hst) with h | h
    · exact hn (h ▸ refl s)
    · exact Nat.find_min hex (Nat.sub_lt (by omega) one_pos) ⟨h, hn⟩
  have hsm := long s has t hst hPt
  have hcost := segment s has t hst hPt
  have hstep : F s + 1 ≤ F t := by
    have h₁ : Real.log (2 + (t - s : ℕ)) * (∑ k ∈ Finset.Ico s t, μ k) ≤
        Real.log (2 + t) * ∑ k ∈ Finset.Ico s t, μ k :=
      mul_le_mul_of_nonneg_right (hmono (Nat.sub_le _ _)) (hs _ _)
    have h₂ : Real.log (2 + s) * (∑ k ∈ Finset.Ico a s, μ k) ≤
        Real.log (2 + t) * ∑ k ∈ Finset.Ico a s, μ k :=
      mul_le_mul_of_nonneg_right (hmono hst.le) (hs _ _)
    simp only [F]
    rw [← Finset.sum_Ico_consecutive μ has hst.le, mul_add, div_add_one hc.ne']
    exact div_le_div_of_nonneg_right (add_le_add h₂ (hcost.trans h₁)) hc.le
  have hGt : G t := by
    refine ⟨has.trans hst.le, fun k hk hk' => ?_⟩
    have h₁ := cross s has k (hsm.trans hk)
      (extend s has (t - 1) (Nat.le_sub_one_of_lt hst) hprev k (hst.le.trans hk) (by omega))
    have h₂ := mul_le_mul_of_nonneg_left hstep hL
    linarith
  exact Nat.findGreatest_is_greatest hst htj hGt

/-- The contradiction for segments cut at a predicate. -/
theorem false_of_segment {m D μ : ℕ → ℝ} {P P' : ℕ → ℕ → Prop}
    (hm : ∀ᶠ j in atTop, 0 < m j) (hμ : ∀ j, 0 ≤ μ j) (sμ : Summable μ) (refl : ∀ i, P i i)
    (segment : ∃ c > 0, ∃ j₀, ∀ i ≥ j₀, ∀ j > i, ¬ P i j →
      c ≤ Real.log (2 + (j - i : ℕ)) * ∑ k ∈ Finset.Ico i j, μ k)
    (extend : ∀ M : ℕ, ∃ j₀, ∀ i ≥ j₀, ∀ j ≥ i, P i j → ∀ k, i ≤ k → k ≤ j + M → P' i k)
    (cross : ∃ M j₀ : ℕ, ∃ C > 0, ∀ i ≥ j₀, ∀ j ≥ i + M, P' i j → m i ≤ C * m j)
    (sD : Summable D)
    (contact : ∃ C > 0, ∀ᶠ j : ℕ in atTop, m j ^ 2 ≤ C * Real.sqrt j * D j) : False := by
  obtain ⟨c, hc, j₁, segment⟩ := segment
  obtain ⟨M, j₂, C, hC, cross⟩ := cross
  obtain ⟨K, hK, contact⟩ := contact
  obtain ⟨j₃, extend⟩ := extend (1 + M)
  obtain ⟨j₄, hj₄⟩ := eventually_atTop.mp hm
  let l (j : ℕ) := -Real.log (m j)
  let L := max (Real.log C) 0
  have hL : 0 ≤ L := le_max_right _ _
  have hlogM : 0 < Real.log (2 + (M : ℝ)) :=
    Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) M])
  let σ := min (c / (4 * (L + 1))) (c / (2 * Real.log (2 + M)))
  have hσ : 0 < σ := by positivity
  obtain ⟨a, ha, ha'⟩ := (((tendsto_sum_nat_add μ).eventually (gt_mem_nhds hσ)).and
    (eventually_ge_atTop (j₁ + j₂ + j₃ + j₄))).exists
  have hmass (i j : ℕ) (hi : a ≤ i) : ∑ k ∈ Finset.Ico i j, μ k ≤ σ := by
    refine le_trans ?_ ha.le
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left hi)
      fun _ _ _ => hμ _).trans ?_
    rw [Finset.sum_Ico_eq_sum_range]
    simp only [add_comm a]
    exact ((summable_nat_add_iff a).mpr sμ).sum_le_tsum _ fun k _ => hμ _
  obtain ⟨A, hA⟩ : ∃ A, ∀ j ≤ a + M, l j ≤ A := by
    obtain ⟨A, hA⟩ := ((Finset.range (a + M + 1)).image l).bddAbove
    exact ⟨A, fun j hj => hA (Finset.mem_coe.mpr (Finset.mem_image_of_mem _
      (Finset.mem_range.mpr (by omega))))⟩
  refine false_of_slow (a := a) (B := A + L) hm sD hK contact fun j hj => ?_
  have hb := cost_segment (l := l) (P := P) (P' := P') hL hc hμ refl
    (fun i hi j hij h k hk hk' => extend i (by omega) j hij h k hk (by omega))
    (fun i hi j hij h => by
      by_contra! hn
      have h₁ := segment i (by omega) j hij h
      have h₂ : ((j - i : ℕ) : ℝ) ≤ M := by exact_mod_cast (by omega : j - i ≤ M)
      have h₃ : Real.log (2 + (j - i : ℕ)) ≤ Real.log (2 + M) :=
        Real.log_le_log (by positivity) (by linarith)
      have h₄ := (hmass i j hi).trans (min_le_right _ _)
      have h₅ := mul_le_mul h₃ h₄ (Finset.sum_nonneg fun k _ => hμ k) hlogM.le
      rw [show Real.log (2 + (M : ℝ)) * (c / (2 * Real.log (2 + M))) = c / 2 by field_simp] at h₅
      linarith)
    (fun i hi j hij h => segment i (by omega) j hij h)
    (fun i hi j hij h => by
      have h₁ := cross i (by omega) j hij h
      have h₂ := hj₄ i (by omega)
      have h₃ := hj₄ j (by omega)
      have h₄ := Real.log_le_log h₂ h₁
      rw [Real.log_mul hC.ne' h₃.ne'] at h₄
      have h₅ := le_max_left (Real.log C) 0
      change -Real.log (m j) ≤ -Real.log (m i) + L
      linarith) hA hj
  have hlog : 0 ≤ Real.log (2 + (j : ℝ)) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have h₁ : L * (Real.log (2 + j) * (∑ k ∈ Finset.Ico a j, μ k) / c) ≤ Real.log (2 + j) / 4 := by
    calc
      _ ≤ L * (Real.log (2 + j) * (c / (4 * (L + 1))) / c) := by
        gcongr
        exact (hmass a j le_rfl).trans (min_le_left _ _)
      _ = Real.log (2 + j) / 4 * (L / (L + 1)) := by field_simp
      _ ≤ _ := mul_le_of_le_one_right (by positivity)
        ((div_le_one (by positivity)).mpr (by linarith))
  rw [mul_add, mul_one] at hb
  change l j ≤ _
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Combine
