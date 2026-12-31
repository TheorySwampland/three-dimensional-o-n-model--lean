module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Value
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! On a single shell a positive scaling step contracts the integrated norm up to the norm of its nilpotent remainder. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion


open Filter MeasureTheory Finset
open UniqueCFT.Rigidity.Profile (Vector)
open UniqueCFT.Rigidity.Ward (integral_shift_scale)
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r q : ℝ} {G F : Vector → E}

def shell (r : ℝ) (n : ℕ) : Set Vector := {x | r^(n+1) ≤ ‖x‖ ∧ ‖x‖ ≤ r^n}

theorem shell_compact (r : ℝ) (n : ℕ) : IsCompact (shell r n) := by
  have he : shell r n = Metric.closedBall 0 (r^n) ∩ {x | r^(n+1) ≤ ‖x‖} := by
    ext x
    simp [shell,Metric.mem_closedBall,and_comm]
  rw [he]
  exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)

theorem shell_ne (hr : 0 < r) {n : ℕ} {x : Vector} (hx : x ∈ shell r n) : x ≠ 0 :=
  norm_pos_iff.mp ((pow_pos hr _).trans_le hx.1)

omit [NormedSpace ℝ E] in
theorem shell_integrable (hr : 0 < r) (hg : ContinuousOn G {x | x ≠ 0}) (n : ℕ) :
    IntegrableOn G (shell r n) :=
  (hg.mono (fun _ hx => shell_ne hr hx)).integrableOn_compact (shell_compact _ _)

omit [NormedSpace ℝ E] in
theorem shell_change (hr : 0 < r) (G : Vector → E) (n : ℕ) :
    (∫ x in shell r (n+1), ‖G x‖) = r^3 * ∫ x in shell r n, ‖G (r • x)‖ := by
  rw [← integral_indicator (shell_compact _ _).measurableSet,integral_shift_scale _ 0 hr,
    ← integral_indicator (shell_compact _ _).measurableSet,smul_eq_mul]
  refine congrArg (r^3 * ·) (integral_congr_ae (Eventually.of_forall fun x => ?_))
  simp only [zero_add]
  have he : r • x ∈ shell r (n+1) ↔ x ∈ shell r n := by
    change r^(n+1+1) ≤ ‖r • x‖ ∧ ‖r • x‖ ≤ r^(n+1) ↔ _
    rw [norm_smul_of_nonneg hr.le,pow_succ',mul_le_mul_iff_right₀ hr,pow_succ' r n,
      mul_le_mul_iff_right₀ hr,← pow_succ']
    rfl
  by_cases h : x ∈ shell r n
  · rw [Set.indicator_of_mem (he.mpr h),Set.indicator_of_mem h]
  rw [Set.indicator_of_notMem (he.not.mpr h),Set.indicator_of_notMem h]

def shellNorm (r : ℝ) (G : Vector → E) (n : ℕ) := ∫ x in shell r n, ‖G x‖

omit [NormedSpace ℝ E] in
theorem shell_nonneg (n : ℕ) : 0 ≤ shellNorm r G n :=
  integral_nonneg fun _ => norm_nonneg _

theorem shell_bound (hr : 0 < r) (hq : 0 ≤ q) (hg : ContinuousOn G {x | x ≠ 0})
    (hf : ContinuousOn F {x | x ≠ 0}) (h : ∀ x ≠ 0, G (r • x) = q • G x + F x) (n : ℕ) :
    shellNorm r G (n+1) ≤ r^3*q * shellNorm r G n + r^3 * shellNorm r F n := by
  have hg₀ := (shell_integrable hr hg n).norm
  have hf₀ := (shell_integrable hr hf n).norm
  have hh : IntegrableOn (fun x => G (r • x)) (shell r n) :=
    shell_integrable hr (hg.comp (continuous_const.smul continuous_id').continuousOn
      (fun _ hx => smul_ne_zero hr.ne' hx)) n
  rw [shellNorm,shell_change hr,shellNorm,shellNorm,mul_assoc,← mul_add,
    ← integral_const_mul q,← integral_add ((hg₀.const_mul q)) hf₀]
  refine mul_le_mul_of_nonneg_left (integral_mono_ae hh.norm ((hg₀.const_mul q).add hf₀)
    (ae_restrict_of_forall_mem (shell_compact _ _).measurableSet (fun x hx => ?_))) (by positivity)
  dsimp only
  rw [h _ (shell_ne hr hx)]
  simpa only [norm_smul_of_nonneg hq] using norm_add_le (q • G x) (F x)

theorem summable_step {f g : ℕ → ℝ} (hq : q < 1) (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n)
    (hs : Summable g) (h : ∀ n, f (n+1) ≤ q * f n + g n) : Summable f := by
  refine summable_of_sum_range_le hf (c := (f 0 + ∑' n, g n)/(1-q)) fun n => ?_
  have ht := sum_le_sum (s := range n) fun j _ => h j
  rw [sum_add_distrib,← mul_sum] at ht
  have hv := Finset.sum_range_sub f n
  rw [sum_sub_distrib] at hv
  rw [le_div_iff₀ (by linarith only [hq])]
  linarith only [hs.sum_le_tsum (range n) (fun j _ => hg j),ht,hv,hf n]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion
end
