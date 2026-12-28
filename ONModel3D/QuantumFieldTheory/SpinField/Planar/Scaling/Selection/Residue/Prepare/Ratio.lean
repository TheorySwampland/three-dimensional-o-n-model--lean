module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare.Pull
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Tactic.Positivity

/-! Extract one comparison between two real sequences, allowing
either sequence to hit zero. Ratios are only used after checking
the exact multiplication identities at those points. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare

open Filter Metric
open scoped Topology

theorem ratio (x t : ℕ → ℝ) :
    (∃ v, Tendsto v atTop (𝓝 (0:ℝ)) ∧ ∀ᶠ n in atTop, t n = x n * v n) ∨
    ∃ (σ : ℕ → ℕ) (v : ℕ → ℝ) (c : ℝ), Tendsto σ atTop atTop ∧ Tendsto v atTop (𝓝 c) ∧
      ∀ᶠ n in atTop, x (σ n) = t (σ n) * v n := by
  by_cases h : ∃ R ≥ (0:ℝ), ∃ᶠ n in atTop, |x n| ≤ R * |t n|
  · right
    obtain ⟨R,hR,h⟩ := h
    obtain ⟨τ,hτ,hb⟩ := exists_seq_forall_of_frequently h
    let v := fun n => x (τ n) / t (τ n)
    have hv (n) : v n ∈ closedBall (0:ℝ) R := by
      rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs]
      by_cases ht : t (τ n) = 0
      · simpa [v,ht] using hR
      unfold v
      rw [abs_div]
      exact (div_le_iff₀ (abs_pos.mpr ht)).mpr (hb n)
    obtain ⟨c,_,φ,hφ,he⟩ := (isCompact_closedBall (0:ℝ) R).tendsto_subseq hv
    refine ⟨τ ∘ φ,v ∘ φ,c,hτ.comp hφ.tendsto_atTop,he,Eventually.of_forall fun n => ?_⟩
    by_cases ht : t (τ (φ n)) = 0
    · have hx := hb (φ n)
      rw [ht,abs_zero,mul_zero,abs_nonpos_iff] at hx
      rw [Function.comp_apply,ht,hx,zero_mul]
    exact (mul_div_cancel₀ _ ht).symm
  left
  have hb (R : ℝ) (hR : 0 ≤ R) : ∀ᶠ n in atTop, R * |t n| < |x n| :=
    (not_frequently.mp (show ¬ ∃ᶠ n in atTop, |x n| ≤ R * |t n| from
      fun he => h ⟨R,hR,he⟩)).mono fun _ hn => lt_of_not_ge hn
  refine ⟨fun n => t n / x n,Metric.tendsto_nhds.mpr ?_,?_⟩
  · intro ε hε
    filter_upwards [hb ε⁻¹ (by positivity)] with n hn
    have hx := (mul_nonneg (inv_nonneg.mpr hε.le) (abs_nonneg _)).trans_lt hn
    rw [dist_zero_right,Real.norm_eq_abs,abs_div,div_lt_iff₀ hx]
    exact (inv_mul_lt_iff₀ hε).mp hn
  filter_upwards [hb 0 le_rfl] with n hn
  rw [zero_mul] at hn
  exact (mul_div_cancel₀ _ (abs_pos.mp hn)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare
