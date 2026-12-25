module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Power
import Mathlib.Algebra.Order.Star.Real

/-! One matrix dominates the weighted powers of an increasing sequence of positive
matrices, the grouping by dyadic norms in positive/dominance.md (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten

open Matrix Finset

variable {n : Type} [Fintype n] [DecidableEq n] {p q r r' : ℝ}

theorem eq_zero_of_top {m : Type} [Fintype m] {A : Matrix m n ℝ} (h : top A = 0) : A = 0 := by
  refine Matrix.ext_of_mulVec_single fun j => ?_
  have h1 := mulVec_dot_le A (Pi.single j 1)
  rw [h, zero_pow two_ne_zero, zero_mul] at h1
  rw [dotProduct_self_eq_zero.mp (h1.antisymm (dotProduct_self_nonneg' _)), zero_mulVec]

theorem eq_zero_of_norm {m : Type} [Fintype m] (hp : 1 ≤ p) {A : Matrix m n ℝ}
    (h : norm p A = 0) : A = 0 :=
  eq_zero_of_top ((top_nonneg A).antisymm' ((top_le_norm hp A).trans_eq h))

/-- The constant of the domination. -/
def growth (q r : ℝ) : ℝ := (1 - (1/2)^(q-1))⁻¹ * ((1/2)^(q-r) + 1)

theorem half_rpow_lt (hq : 1 < q) : (1/2:ℝ)^(q-1) < 1 :=
  Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)

theorem growth_nonneg (hq : 1 < q) (r : ℝ) : 0 ≤ growth q r :=
  mul_nonneg (inv_nonneg.mpr (by linarith [half_rpow_lt hq]))
    (add_nonneg (Real.rpow_nonneg (by norm_num) _) zero_le_one)

theorem growth_step (hq : 1 < q) (r : ℝ) :
    growth q r * (1/2)^(q-1) + ((1/2)^(q-r) + 1) = growth q r := by
  have h1 : (1 - (1/2:ℝ)^(q-1)) ≠ 0 := by linarith [half_rpow_lt hq]
  have h2 : (1 - (1/2:ℝ)^(q-1)) * growth q r = (1/2)^(q-r) + 1 := mul_inv_cancel_left₀ h1 _
  linarith

omit [Fintype n] [DecidableEq n] in
theorem smul_posSemidef {A : Matrix n n ℝ} (h : A.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    (c • A).PosSemidef := h.smul hc

omit [Fintype n] [DecidableEq n] in
theorem Below.smul_left {A B : Matrix n n ℝ} (hB : B.PosSemidef) (h : Below A B) {c d : ℝ}
    (hc : 0 ≤ c) (hcd : c ≤ d) : Below (c • A) (d • B) := by
  refine (h.smul hc).trans ?_
  rw [Below, ← sub_smul]
  exact smul_posSemidef hB (sub_nonneg.mpr hcd)

/-- One matrix dominates all weighted powers. -/
theorem exists_increase (hq : 1 < q) (h : r.HolderConjugate r') (hr : r ≤ 2)
    {Y : ℕ → Matrix n n ℝ} (hY : ∀ t, (Y t).PosSemidef) (hi : ∀ t, Below (Y t) (Y (t+1))) (T : ℕ) :
    ∃ Θ : Matrix n n ℝ, Θ.PosSemidef ∧ norm r' Θ ≤ growth q r * norm r (Y T) ^ (q-1) ∧
      ∀ t ≤ T, Below (norm r (Y t) ^ (q-r) • power (hY t) (r-1)) Θ := by
  have hr1 := h.lt
  have hY' {s t : ℕ} (hst : s ≤ t) : Below (Y s) (Y t) := by
    induction t, hst using Nat.le_induction with
    | base => exact Below.refl _
    | succ t _ ih => exact ih.trans (hi t)
  have hN {s t : ℕ} (hst : s ≤ t) : norm r (Y s) ≤ norm r (Y t) :=
    norm_mono hr1.le (hY s) (hY' hst)
  have hP {s t : ℕ} (hst : s ≤ t) : Below (power (hY s) (r-1)) (power (hY t) (r-1)) :=
    power_mono (hY s) (hY t) (hY' hst) (by linarith) (by linarith)
  have hn (t : ℕ) : norm r' (power (hY t) (r-1)) = norm r (Y t) ^ (r-1) :=
    norm_power (hY t) hr1.le h.symm.lt.le h.sub_one_mul_conj
  have hw (t : ℕ) : 0 ≤ norm r (Y t) ^ (q-r) := Real.rpow_nonneg (norm_nonneg r _) _
  have hm (c : ℝ) (hc : 0 < c) : c ^ (q-r) * c ^ (r-1) = c ^ (q-1) := by
    rw [← Real.rpow_add hc]; congr 1; ring
  induction T using Nat.strong_induction_on with
  | _ T ih =>
  rcases (norm_nonneg r (Y T)).eq_or_lt with h0 | h0
  · refine ⟨0, PosSemidef.zero, ?_, fun t ht => ?_⟩
    · rw [norm_zero h.symm.lt]
      exact mul_nonneg (growth_nonneg hq r) (Real.rpow_nonneg (norm_nonneg r _) _)
    · have h1 : norm r (Y t) = 0 := ((hN ht).trans_eq h0.symm).antisymm (norm_nonneg r _)
      have h2 : power (hY t) (r-1) = 0 := eq_zero_of_norm h.symm.lt.le (by
        rw [hn, h1, Real.zero_rpow (by linarith)])
      rw [h2, smul_zero]
      exact Below.refl 0
  have hhalf (t : ℕ) (ht : t ≤ T) (h1 : norm r (Y T) / 2 < norm r (Y t)) :
      norm r (Y t) ^ (q-r) ≤ ((1/2)^(q-r) + 1) * norm r (Y T) ^ (q-r) := by
    have h3 : 0 < norm r (Y t) := lt_trans (by linarith) h1
    have h4 : 0 ≤ (1/2:ℝ)^(q-r) * norm r (Y T) ^ (q-r) := mul_nonneg
      (Real.rpow_nonneg (by norm_num) _) (hw T)
    rcases le_total 0 (q-r) with h2 | h2
    · have := Real.rpow_le_rpow h3.le (hN ht) h2
      linarith
    · have h5 := Real.rpow_le_rpow_of_nonpos (by linarith) h1.le h2
      rw [div_eq_mul_one_div, mul_comm, Real.mul_rpow (by norm_num) h0.le] at h5
      linarith [hw T]
  obtain ⟨Θ,hΘ,h1,h2⟩ : ∃ Θ : Matrix n n ℝ, Θ.PosSemidef ∧
      norm r' Θ ≤ growth q r * ((1/2)^(q-1) * norm r (Y T) ^ (q-1)) ∧
      ∀ t ≤ T, norm r (Y t) ≤ norm r (Y T) / 2 →
        Below (norm r (Y t) ^ (q-r) • power (hY t) (r-1)) Θ := by
    by_cases h1 : ∃ t ≤ T, norm r (Y t) ≤ norm r (Y T) / 2
    · classical
      obtain ⟨t,ht,h1⟩ := h1
      let s := Nat.findGreatest (fun t => norm r (Y t) ≤ norm r (Y T) / 2) T
      have hs : norm r (Y s) ≤ norm r (Y T) / 2 := Nat.findGreatest_spec
        (P := fun t => norm r (Y t) ≤ norm r (Y T) / 2) ht h1
      have hsT : s < T := lt_of_le_of_ne (Nat.findGreatest_le T) fun h2 => by
        rw [h2] at hs; linarith
      obtain ⟨Θ,hΘ,h2,h3⟩ := ih s hsT
      refine ⟨Θ,hΘ,h2.trans (mul_le_mul_of_nonneg_left ?_ (growth_nonneg hq r)),
        fun u hu h4 => h3 u (Nat.le_findGreatest hu h4)⟩
      rw [← Real.mul_rpow (by norm_num) h0.le]
      exact Real.rpow_le_rpow (norm_nonneg r _) (by linarith) (by linarith)
    · push Not at h1
      refine ⟨0, PosSemidef.zero, ?_, fun t ht h2 => absurd h2 (h1 t ht).not_ge⟩
      rw [norm_zero h.symm.lt]
      exact mul_nonneg (growth_nonneg hq r) (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
        (Real.rpow_nonneg h0.le _))
  let c : ℝ := ((1/2)^(q-r) + 1) * norm r (Y T) ^ (q-r)
  have hc : 0 ≤ c := mul_nonneg (add_nonneg (Real.rpow_nonneg (by norm_num) _) zero_le_one) (hw T)
  have hp := power_posSemidef (hY T) (r-1)
  have hcp := smul_posSemidef hp hc
  refine ⟨Θ + c • power (hY T) (r-1), hΘ.add hcp, ?_, fun t ht => ?_⟩
  · refine (norm_add_le h.symm.lt _ _).trans ?_
    rw [norm_smul h.symm.lt, abs_of_nonneg hc, hn, mul_assoc, hm _ h0, ← growth_step hq r]
    linarith
  · rcases le_or_gt (norm r (Y t)) (norm r (Y T) / 2) with h3 | h3
    · have h4 := (h2 t ht h3).add (below_zero hcp)
      rwa [add_zero] at h4
    · have h4 := (below_zero hΘ).add ((hP ht).smul_left hp (hw t) (hhalf t ht h3))
      rwa [zero_add] at h4

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten
end
