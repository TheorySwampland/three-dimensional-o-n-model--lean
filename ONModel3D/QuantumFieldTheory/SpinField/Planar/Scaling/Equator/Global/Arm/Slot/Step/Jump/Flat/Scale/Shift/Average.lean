module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Shift.Cost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Average the moment difference before estimating it. Only the
terminal and initial intervals of length A/2 survive. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Shift

open Set MeasureTheory Filter Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {M K A P N c ε : ℝ}
    {H : ℝ → ℝ → ℝ} {E : ℝ → ℝ}

private theorem edges {f : ℝ → ℝ} {d : ℝ} (hp : 0 < P)
    (hd : 0 ≤ d) (hb : d ≤ P)
    (hi : IntervalIntegrable f volume P (3*P))
    (hf : ∀ n ∈ Icc P (3*P), |f n| ≤ 3*P*c) :
    |∫ x in P..(2*P), f (x+d) - f x| ≤ 2 * (3*P*c*d) := by
  have hi' {u v : ℝ} (hu : P ≤ u) (huv : u ≤ v) (hv : v ≤ 3*P) :
      IntervalIntegrable f volume u v :=
    hi.mono_set (by rw [uIcc_of_le (by linarith : P ≤ 3*P),uIcc_of_le huv]; exact Icc_subset_Icc hu hv)
  have hr (u : ℝ) (hu : P ≤ u) (hu' : u+d ≤ 3*P) :
      |∫ x in u..u+d, f x| ≤ 3*P*c*d := by
    rw [← Real.norm_eq_abs]
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := 3*P*c) ?_).trans_eq
    · rw [add_sub_cancel_left,abs_of_nonneg hd]
    intro x hx
    rw [uIoc_of_le (le_add_of_nonneg_right hd)] at hx
    rw [Real.norm_eq_abs]
    exact hf x ⟨hu.trans hx.1.le,hx.2.trans hu'⟩
  have h₁ := hi' le_rfl (le_add_of_nonneg_right hd) (by linarith)
  have h₂ := hi' (le_add_of_nonneg_right hd) (by linarith : P+d ≤ 2*P+d) (by linarith)
  have h₃ := hi' le_rfl (by linarith : P ≤ 2*P) (by linarith)
  have h₄ := hi' (by linarith : P ≤ 2*P) (le_add_of_nonneg_right hd) (by linarith)
  have h₅ : IntervalIntegrable (fun x => f (x+d)) volume P (2*P) := by
    simpa only [add_sub_cancel_right] using h₂.comp_add_right d
  have he := intervalIntegral.integral_add_adjacent_intervals h₁ h₂
  rw [← intervalIntegral.integral_add_adjacent_intervals h₃ h₄] at he
  rw [intervalIntegral.integral_sub h₅ h₃,intervalIntegral.integral_comp_add_right,
    show (∫ x in (P+d)..(2*P+d), f x) - (∫ x in P..(2*P), f x) =
      (∫ x in (2*P)..(2*P+d), f x) - (∫ x in P..(P+d), f x) by linarith only [he],
    show 2*(3*P*c*d) = 3*P*c*d + 3*P*c*d by ring]
  exact (abs_sub _ _).trans (add_le_add
    (hr (2*P) (by linarith) (by linarith)) (hr _ le_rfl (by linarith)))

theorem Quota.cost (h : Quota H A P c) (hm : Measurable (Function.uncurry H))
    (ha : 0 < A) (hp : 10*A ≤ P) (hc : 0 ≤ c) :
    |mean H A P| ≤ 7*A*c := by
  have hp' : 0 < P := by linarith only [ha,hp]
  have hi : IntervalIntegrable (moment H A) volume P (3*P) := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith only [hp'] : P ≤ 3*P)).mpr
    exact (integrableOn_const (μ := volume) (C := 3*P*c) measure_Icc_lt_top.ne).mono'
      (measurable_moment hm A).aestronglyMeasurable ((ae_restrict_mem measurableSet_Icc).mono fun N hn =>
        (Real.norm_eq_abs _).trans_le (h.moment_bound ha hp hn))
  have hn := edges hp' (half_pos ha).le (by linarith only [ha,hp]) hi (fun _ =>
    h.moment_bound ha hp)
  let g := fun N => moment H A (N+A/2) - moment H A N
  have he : |∫ N in P..(2*P), row H A N - g N| ≤ 4*A*c*P := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 4*A*c) ?_).trans_eq ?_
    · intro N hN
      rw [uIoc_of_le (by linarith : P ≤ 2*P)] at hN
      rw [Real.norm_eq_abs]
      exact h.row_bound ha hp hN.1.le
    rw [show 2*P-P=P by ring,abs_of_pos hp']
  have h₀ : P ≤ 2*P := by linarith
  have h₁ : IntervalIntegrable g volume P (2*P) := by
    apply IntervalIntegrable.sub
    · refine (hi.comp_add_right (A/2)).mono_set ?_
      rw [uIcc_of_le h₀,uIcc_of_le (by linarith only [hp'] : P - A/2 ≤ 3*P - A/2)]
      exact Icc_subset_Icc (by linarith) (by linarith)
    exact hi.mono_set (by
      rw [uIcc_of_le (by linarith : P ≤ 3*P),uIcc_of_le h₀]
      exact Icc_subset_Icc_right (by linarith))
  rw [mean,abs_div,abs_of_pos hp',div_le_iff₀ hp']
  by_cases h₂ : IntervalIntegrable (row H A) volume P (2*P)
  · rw [intervalIntegral.integral_sub h₂ h₁] at he
    have hn' : |∫ N in P..(2*P), g N| ≤ 2 * (3*P*c*(A/2)) := hn
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp he).1,(abs_le.mp he).2,
      (abs_le.mp hn').1,(abs_le.mp hn').2]
  rw [intervalIntegral.integral_undef h₂,abs_zero]
  positivity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Shift
end
