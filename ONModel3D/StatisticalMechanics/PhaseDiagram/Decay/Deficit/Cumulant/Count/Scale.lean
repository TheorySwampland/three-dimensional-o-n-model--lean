module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count.Energy

/-! The choice of the last layer: it is the last one with its enlarged scale below the scale `L`,
so that a fixed power of the ratio is lost, and the layers above a given thickness give a power of
it. The proof of theorem B of research/phase-diagram/work/deficit-merge.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count

open Finset
open Table.Layer

variable {M L ε : ℝ}

theorem exists_last (hM : 1 < M) (hε : 0 ≤ ε) (hε1 : ε ≤ 1/10^6) (hL : 1 ≤ L) :
    ∃ J : ℕ, (∀ j ∈ Icc 1 J, upper M L ε 11 j ≤ L) ∧ M ^ J ≤ L ∧ L ≤ M ^ 13 * M ^ J ∧
      (L < M → J = 0) := by
  have hM0 : 0 < M := by linarith
  have hex : ∃ J, L < upper M L ε 11 (J+1) := by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt L hM
    refine ⟨j, ?_⟩
    by_contra hn
    have h1 := (upper_gap hM hε hε1 hL (not_lt.1 hn)).2.2
    rw [pow_succ] at h1
    nlinarith [pow_pos hM0 j]
  let J := Nat.find hex
  have h1 : ∀ j ∈ Icc 1 J, upper M L ε 11 j ≤ L := fun j hj => by
    obtain ⟨h1, h2⟩ := mem_Icc.1 hj
    have := Nat.find_min hex (m := j-1) (by omega)
    rw [Nat.sub_add_cancel h1] at this
    exact not_lt.1 this
  have h2 : M ^ J ≤ L := by
    rcases Nat.eq_zero_or_pos J with h | h
    · rw [h, pow_zero]; exact hL
    · exact (upper_gap hM hε hε1 hL (h1 J (mem_Icc.2 ⟨h, le_rfl⟩))).2.2
  refine ⟨J, h1, h2, ?_, fun h => ?_⟩
  · have h3 : L < upper M L ε 11 (J+1) := Nat.find_spec hex
    set z := L / M ^ J with hz
    have hz1 : 1 ≤ z := (one_le_div (by positivity)).2 h2
    have hz0 : 0 < z := by linarith
    have hLz : L = z * M ^ J := by rw [hz]; field_simp
    have h4 : z ≤ M ^ 12 * z ^ ε := by
      have e : L / M ^ (J+1) ≤ z := by
        rw [hz, pow_succ]
        exact div_le_div_of_nonneg_left (by linarith) (by positivity)
          (le_mul_of_one_le_right (by positivity) hM.le)
      have h5 := Real.rpow_le_rpow (by positivity) e hε
      have h6 : L < M ^ 12 * z ^ ε * M ^ J := by
        refine h3.trans_le ?_
        calc upper M L ε 11 (J+1) = M ^ 12 * M ^ J * (L / M ^ (J+1)) ^ ε := by rw [upper]; ring
          _ ≤ M ^ 12 * M ^ J * z ^ ε := by gcongr
          _ = _ := by ring
      rw [hLz] at h6
      exact (lt_of_mul_lt_mul_right h6 (by positivity)).le
    have h7 : z ^ (1 - ε) ≤ M ^ 12 := by
      rw [Real.rpow_sub hz0, Real.rpow_one, div_le_iff₀ (by positivity)]; exact h4
    have h8 : z ≤ M ^ 13 := by
      by_contra hn
      push Not at hn
      have h9 : (M ^ 13) ^ (1 - ε) ≤ z ^ (1 - ε) :=
        Real.rpow_le_rpow (by positivity) hn.le (by linarith [(by norm_num : (1:ℝ)/10^6 ≤ 1)])
      have h10 : (M:ℝ) ^ (12:ℝ) < (M ^ 13) ^ (1 - ε) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hM0.le]
        refine Real.rpow_lt_rpow_of_exponent_lt hM ?_
        push_cast
        have : ε ≤ 1/13/2 := hε1.trans (by norm_num)
        linarith
      rw [show (12:ℝ) = ((12:ℕ):ℝ) by norm_num, Real.rpow_natCast] at h10
      linarith
    rw [hLz]
    exact mul_le_mul_of_nonneg_right h8 (by positivity)
  · by_contra hJ
    have h3 := (upper_gap hM hε hε1 hL (h1 J (mem_Icc.2 ⟨by omega, le_rfl⟩))).2.2
    have h4 : M ≤ M ^ J := le_self_pow₀ hM.le hJ
    linarith

open scoped Classical in
/-- The layers above the thickness `Λ` give a power of its ratio to the scale. -/
theorem thick_count {Λ θ : ℝ} {J : ℕ} (hM : 1 < M) (hL : 1 ≤ L) (hJ : L ≤ M ^ 13 * M ^ J)
    (hΛ : 1 ≤ Λ) (hθ : 0 ≤ θ) : Real.exp (-(Real.log M * (θ * #{j ∈ Icc 1 J | Λ ≤ M ^ j}))) ≤
      (M ^ 13) ^ θ * min 1 (Λ / L) ^ θ := by
  have hM0 : 0 < M := by linarith
  set m := #{j ∈ Icc 1 J | Λ ≤ M ^ j}
  have e : Real.exp (-(Real.log M * (θ * m))) = ((M ^ m)⁻¹) ^ θ := by
    rw [Real.rpow_def_of_pos (by positivity), Real.log_inv, Real.log_pow]
    congr 1; ring
  rw [e, ← Real.mul_rpow (by positivity) (by positivity)]
  refine Real.rpow_le_rpow (by positivity) ?_ hθ
  have hm1 : (1:ℝ) ≤ M ^ m := one_le_pow₀ hM.le
  have h13 : (1:ℝ) ≤ M ^ 13 := one_le_pow₀ hM.le
  rw [mul_min_of_nonneg _ _ (by positivity), mul_one]
  refine le_min ((inv_le_one_of_one_le₀ hm1).trans h13) ?_
  set k := #{j ∈ Icc 1 J | ¬ Λ ≤ M ^ j} with hk
  have hkm : m + k = J := by
    rw [hk, card_filter_add_card_filter_not, Nat.card_Icc, Nat.add_sub_cancel]
  have hkΛ : M ^ k ≤ Λ := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h, pow_zero]; exact hΛ
    · have hsub : ({j ∈ Icc 1 J | ¬ Λ ≤ M ^ j} : Finset ℕ) ⊆
          Icc 1 (({j ∈ Icc 1 J | ¬ Λ ≤ M ^ j} : Finset ℕ).max' (card_pos.1 h)) := fun j hj =>
        mem_Icc.2 ⟨(mem_Icc.1 (mem_filter.1 hj).1).1, le_max' _ _ hj⟩
      have h1 := card_le_card hsub
      rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
      have h2 := (mem_filter.1 (max'_mem _ (card_pos.1 h))).2
      exact (pow_le_pow_right₀ hM.le h1).trans (not_le.1 h2).le
  rw [inv_eq_one_div, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by linarith), one_mul]
  calc L ≤ M ^ 13 * M ^ J := hJ
    _ = M ^ 13 * M ^ k * M ^ m := by rw [← hkm, pow_add]; ring
    _ ≤ M ^ 13 * Λ * M ^ m := by gcongr

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count
end
