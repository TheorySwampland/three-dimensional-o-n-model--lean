module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Leakage.Definition
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! Each logarithmic tile maps to a doubling interval, with its exact
logarithmic density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Crown

open MeasureTheory Set Real

theorem logarithm (Y : ℝ → ℝ) (x : ℝ) :
    (∫ s in Icc x (x+log 2), Y (exp s)) =
      ∫ r in Icc (exp x) (2*exp x), Y r / r := by
  have hi : exp '' Icc x (x+log 2) = Icc (exp x) (2*exp x) := by
    rw [continuous_exp.image_Icc_of_strictMono exp_strictMono,exp_add,
      exp_log (by norm_num : (0:ℝ) < 2),mul_comm (exp x)]
  have hd (s : ℝ) (_ : s ∈ Icc x (x+log 2)) :
      HasDerivWithinAt exp (exp s) (Icc x (x+log 2)) s :=
    (hasDerivAt_exp s).hasDerivWithinAt
  rw [← hi,integral_image_eq_integral_abs_deriv_smul measurableSet_Icc hd exp_strictMono.injective.injOn]
  congr 1
  funext s
  rw [smul_eq_mul,abs_of_pos (exp_pos _),mul_div_cancel₀ _ (exp_pos _).ne']

theorem tile (f : ℝ → ℝ)
    (hi : ∀ x, IntegrableOn f (Icc x (x+log 2))) {K : ℝ}
    (hk : ∀ x, (∫ s in Icc x (x+log 2), f s) ≤ K) (x : ℝ) (m : ℕ) :
    IntegrableOn f (Icc x (x + m*log 2)) ∧
      (∫ s in Icc x (x + m*log 2), f s) ≤ m*K := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  induction m with
  | zero => simp
  | succ m ih =>
    have ha : x ≤ x+m*log 2 := le_add_of_nonneg_right (by positivity)
    have hb : x + m*log 2 ≤ x + m*log 2 + log 2 := le_add_of_nonneg_right hl.le
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,add_mul,one_mul]
    have hi₁ := (intervalIntegrable_iff_integrableOn_Icc_of_le ha).mpr ih.1
    have hi₂ := (intervalIntegrable_iff_integrableOn_Icc_of_le hb).mpr (hi _)
    refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le (ha.trans hb)).mp
      (hi₁.trans hi₂),?_⟩
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (ha.trans hb),
      ← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂,
      intervalIntegral.integral_of_le ha,intervalIntegral.integral_of_le hb,
      ← integral_Icc_eq_integral_Ioc,← integral_Icc_eq_integral_Ioc]
    exact add_le_add ih.2 (hk _)

theorem band (f : ℝ → ℝ) (h : ∀ s, 0 ≤ f s)
    (hi : ∀ x, IntegrableOn f (Icc x (x+log 2))) {K : ℝ}
    (hk : ∀ x, (∫ s in Icc x (x+log 2), f s) ≤ K)
    {k m : ℕ} (hm : 2*(k:ℝ) ≤ m*log 2) :
    (∫ s in Potential.band k, f s) ≤ m*K := by
  have hc : Potential.band k ⊆ Icc (-(k:ℝ)) (-(k:ℝ)+m*log 2) :=
    Icc_subset_Icc le_rfl (by linarith only [hm])
  obtain ⟨ha,hb⟩ := tile f hi hk (-(k:ℝ)) m
  exact (setIntegral_mono_set ha (.of_forall h) (.of_forall fun _ hu => hc hu)).trans hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Crown
end
