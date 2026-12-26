module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Angular.Expansion

/-! The single-site power series of centerstep/slope.md. For the ordinary
table, testing at an arbitrary radius gives exponential decay at any chosen
rate. All coefficients are relative to the unnormalized partition function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Angular

open Finset
open Moderate.Exchange (tableLog tableLog_update)
open Moderate.Coupling (tableSum tableSum_pos)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V}
  {J t : E → ℝ} {D : ℝ} {w : V → ℝ}

omit [Fintype V] in
theorem update_nonneg (hw : 0 ≤ w) (i : V) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ Function.update w i r := by
  intro j
  by_cases h : j = i
  · subst j
    rw [Function.update_self]
    exact hr
  · rw [Function.update_of_ne h]
    exact hw j

omit [Fintype V] in
theorem update_mem (hw : w ∈ Set.Icc 0 1) (i : V) {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) :
    Function.update w i r ∈ Set.Icc 0 1 := by
  refine ⟨update_nonneg hw.1 i hr.1, fun j => ?_⟩
  by_cases h : j = i
  · subst j
    rw [Function.update_self]
    exact hr.2
  · rw [Function.update_of_ne h]
    exact hw.2 j

theorem hasSum_coeff (_h : Network u v J D) (t : E → ℝ) (hw : 0 ≤ w) (i : V)
    {s : ℝ} (hs : 0 ≤ s) :
    HasSum (fun n : ℕ => coeff u v J t w i n * s ^ n) (Z u v J t (Function.update w i s)) := by
  refine ((hasSum_term u v J t (update_nonneg hw i hs)).tsum_fiberwise
    (fun m => count u v m i)).congr_fun fun n => ?_
  rw [coeff, ← tsum_mul_right]
  refine tsum_congr fun m => ?_
  have hn : count u v m.val i = n := m.property
  rw [term_update, hn]

theorem coeff_zero (h : Network u v J D) (t : E → ℝ) (hw : 0 ≤ w) (i : V) :
    coeff u v J t w i 0 = Z u v J t (Function.update w i 0) := by
  have ht := hasSum_coeff h t hw i le_rfl
  rw [← ht.tsum_eq, tsum_eq_single 0 (fun n hn => by rw [zero_pow hn, mul_zero]), pow_zero,
    mul_one]

/-- Test a single term against the generating function at radius R. -/
theorem coeff_test (h : Network u v J D) (t : E → ℝ) (hw : 0 ≤ w) (i : V) (n : ℕ)
    {R : ℝ} (hR : 0 ≤ R) :
    coeff u v J t w i n * R ^ n ≤ Z u v J t (Function.update w i R) :=
  le_hasSum (hasSum_coeff h t hw i hR) n fun k _ =>
    mul_nonneg (coeff_nonneg h t hw i k) (pow_nonneg hR _)

theorem tableSum_update_le (h : Network u v J D) (hw : w ∈ Set.Icc 0 1) (i : V)
    {R : ℝ} (hR : 0 ≤ R) :
    tableSum u v J (Function.update w i R) ≤
      Real.exp (D ^ 2 / 2 * R) * tableSum u v J (Function.update w i 0) := by
  have he := (tableLog_update h.off h.strength zero_le_one h.degree
    (x := w) (fun j => hw.2 j) i (s := 0) le_rfl hR).2
  rw [mul_one, sub_zero, add_comm] at he
  rw [← Real.log_le_log_iff (tableSum_pos _) (mul_pos (Real.exp_pos _) (tableSum_pos _)),
    Real.log_mul (Real.exp_pos _).ne' (tableSum_pos _).ne', Real.log_exp]
  exact he

theorem coeff_le (h : Network u v J D) (hw : w ∈ Set.Icc 0 1) (i : V) (n : ℕ)
    {R : ℝ} (hR : 0 ≤ R) :
    coeff u v J 0 w i n * R ^ n ≤
      Real.exp (D ^ 2 / 2 * R) * tableSum u v J (Function.update w i 0) := by
  have h₁ := coeff_test h 0 hw.1 i n hR
  rw [Z_zero] at h₁
  exact h₁.trans (tableSum_update_le h hw i hR)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Angular
end
