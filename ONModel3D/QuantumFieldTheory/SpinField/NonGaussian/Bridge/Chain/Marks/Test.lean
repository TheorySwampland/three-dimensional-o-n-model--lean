module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Marks.Part
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.LocalPair

/-! One common time window bounds every subproduct, including its square. A bounded residual error can then be tested against the full product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Marks

open MeasureTheory Filter Set
open scoped ENNReal Topology
variable {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J]
  {b c : Kernel I} {F H : Reading I} {q r u : I → ℝ} {v : J → I → ℝ≥0∞}
  {S T : Finset J} {k n j : ℕ}

variable {E : Type} [Fintype E] {g : Graph I E} {w : I → ℝ}
variable {W : J → I → ℝ} {V : I → ℝ}

omit [DecidableEq I] [DecidableEq J] in
theorem total_le (hW : 0 ≤ W) (hv : ∀ i, W i ≤ V) (S : Finset J) (hu : r ≤ q) :
    total W S q r ≤ dose V q r ^ S.card := by
  rw [total,← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun i _ => dose_nonneg (hW i) hu) fun i _ => ?_
  exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hv i x)
    (sub_nonneg.mpr (hu x))

omit [DecidableEq J] in
theorem moment_le (g : Graph I E) (hw : 0 ≤ w) (k : ℕ)
    (hW : 0 ≤ W) (hv : ∀ i, W i ≤ V) (S : Finset J) :
    moment g w k W S ≤ powerTime g w V k S.card :=
  integral_mono_ae (ensemble_integrable g hw k (total_cont ..))
    (ensemble_integrable g hw k ((dose_cont V 1).pow _))
    ((ensemble_bound g w k).mono fun _ hr => total_le hW hv S hr.2)

omit [DecidableEq J] in
theorem test (g : Graph I E) (hw : 0 ≤ w) (k : ℕ)
    (hW : 0 ≤ W) (hv : ∀ i, W i ≤ V) (S : Finset J) {f : (I → ℝ) → ℝ} {B : ℝ}
    (hc : Continuous f) (hf : ∀ r, 0 ≤ r → r ≤ 1 → 0 ≤ f r ∧ f r ≤ B) :
    |∫ r, total W S 1 r * f r ∂ensemble g w k| ≤
      Real.sqrt (powerTime g w V k (S.card*2)) *
      Real.sqrt (B * ∫ r, f r ∂ensemble g w k) := by
  have ht : Integrable (fun r => (total W S 1 r)^2) (ensemble g w k) :=
    ensemble_integrable g hw k ((total_cont ..).pow _)
  have hu : Integrable (fun r => f r^2) (ensemble g w k) :=
    ensemble_integrable g hw k (hc.pow _)
  refine (OrderedPhase.Wick.abs_integral_mul_le_sqrt ht hu).trans
    (mul_le_mul (Real.sqrt_le_sqrt ?_) (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _))
  · unfold powerTime
    refine integral_mono_ae ht (ensemble_integrable g hw _ ((dose_cont ..).pow _)) ?_
    filter_upwards [ensemble_bound g w k] with r hr
    rw [pow_mul]
    exact pow_le_pow_left₀ (total_nonneg hW S hr.2) (total_le hW hv _ hr.2) _
  · rw [← integral_const_mul]
    refine integral_mono_ae hu ((ensemble_integrable g hw k hc).const_mul B) ?_
    filter_upwards [ensemble_bound g w k] with r hr
    obtain ⟨hn,hb⟩ := hf r hr.1 hr.2
    rw [sq]
    exact mul_le_mul_of_nonneg_right hb hn

theorem part_error (g : Graph I E) (hw : 0 ≤ w) (hn : variance g w 1 = 1)
    (hW : 0 ≤ W) (hv : ∀ i, W i ≤ V) (S : Finset J) (j k : ℕ) :
    |part g w W S j 0 - part g w W S j k| ≤
      Real.sqrt (powerTime g w V j (S.card*2)) *
      Real.sqrt (family g w j 1 - family g w (j+k) 1) := by
  have hi := ensemble_finite g hw j
  have hh := test g hw j hW hv S (B := 1) (f := fun r => 1-family g w k r)
    (continuous_const.sub (continuous_family ..)) (fun r hr hu =>
      ⟨sub_nonneg.mpr (unit_family g hw hn k hr hu),sub_le_self _ (family_nonneg g hw k r)⟩)
  rw [one_mul,integral_sub (integrable_const _) (ensemble_integrable g hw j
    (continuous_family g w k)),integral_const,family_real g hw,smul_eq_mul,mul_one,
      marginal g hw] at hh
  exact (part_gap g hw hn hW _ _ _).trans ((le_abs_self _).trans hh)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Marks
end
