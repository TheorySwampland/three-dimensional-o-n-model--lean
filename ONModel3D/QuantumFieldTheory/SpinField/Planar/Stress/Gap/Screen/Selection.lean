module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A finite sample of a spanning family remains a basis under small perturbations in its span. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen

open Submodule

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ}

omit [FiniteDimensional ℝ E] in
private theorem stable {f : Fin n → E} (hf : LinearIndependent ℝ f) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ W : Fin n → E, (∀ i, ‖W i - f i‖ ≤ δ) →
      ∀ c : Fin n → ℝ, ‖c‖ ≤ C * ‖∑ i, c i • W i‖ := by
  obtain ⟨K,hK,h⟩ := (Fintype.linearCombination ℝ f).injective_iff_antilipschitz.mp
    hf.fintypeLinearCombination_injective
  have hp : 0 < (K : ℝ) := hK
  let δ := (2 * (K : ℝ) * (n + 1))⁻¹
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨2 * (K : ℝ), δ, by positivity, hd, ?_⟩
  intro W hw c
  have h₁ : ‖c‖ ≤ (K : ℝ) * ‖∑ i, c i • f i‖ := by
    simpa only [Fintype.linearCombination_apply] using
      ZeroHomClass.bound_of_antilipschitz (Fintype.linearCombination ℝ f) h c

  have h₂ : ‖∑ i, c i • f i‖ ≤ ‖∑ i, c i • W i‖ + n * (‖c‖ * δ) := by
    refine (norm_le_norm_add_norm_sub _ _).trans (add_le_add le_rfl ?_)
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have he : (n : ℝ) * (‖c‖ * δ) = ∑ _i : Fin n, ‖c‖ * δ := by simp
    rw [he]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← smul_sub, norm_smul]
    exact mul_le_mul (norm_le_pi_norm c i) (hw i) (norm_nonneg _) (norm_nonneg _)
  have h₃ : (K : ℝ) * (n * (‖c‖ * δ)) ≤ ‖c‖ / 2 := by
    refine le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (mul_nonneg (norm_nonneg c) hd.le)) hp.le) ?_
    unfold δ
    exact le_of_eq (by field_simp)
  linarith only [h₁, mul_le_mul_of_nonneg_left h₂ hp.le, h₃]

theorem selection (V : X → E) :
    ∃ n : ℕ, ∃ p : Fin n → X, ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ W : Fin n → E,
      (∀ i, W i ∈ span ℝ (Set.range V)) → (∀ i, ‖W i - V (p i)‖ ≤ δ) →
      ∀ v ∈ span ℝ (Set.range V), ∃ c : Fin n → ℝ,
        (∀ i, |c i| ≤ C * ‖v‖) ∧ ∑ i, c i • W i = v := by
  obtain ⟨f,hr,hs,hf⟩ := exists_fun_fin_finrank_span_eq ℝ (Set.range V)
  choose p hp using hr
  obtain ⟨C,δ,hC,hδ,h⟩ := stable hf
  refine ⟨_,p,C,δ,hC,hδ,?_⟩
  intro W hw he v hv
  have hb := h W (fun i => by rw [← hp i]; exact he i)
  have hi : LinearIndependent ℝ W := by
    refine Fintype.linearIndependent_iff.mpr fun c hc i => ?_
    have hm := hb c
    rw [hc, norm_zero, mul_zero] at hm
    exact congrFun (norm_le_zero_iff.mp hm) i
  have hle : span ℝ (Set.range W) ≤ span ℝ (Set.range V) :=
    span_le.mpr (Set.range_subset_iff.mpr hw)
  have ht : span ℝ (Set.range W) = span ℝ (Set.range V) :=
    Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_span_eq_card hi, Fintype.card_fin])
  rw [← ht] at hv
  obtain ⟨c,hc⟩ := (mem_span_range_iff_exists_fun ℝ).mp hv
  refine ⟨c, fun i => ?_, hc⟩
  rw [← hc, ← Real.norm_eq_abs]
  exact (norm_le_pi_norm c i).trans (hb c)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen
end
