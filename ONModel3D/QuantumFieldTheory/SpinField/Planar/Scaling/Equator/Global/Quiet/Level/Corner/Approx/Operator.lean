module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Mix.Balance
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Mix.Label
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A commutant preparation controls the weighted entropy by its mass
times a logarithmic cost. The extra term vanishes with the norm of the
prepared vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Approx

open Filter MeasureTheory Set
open Level.Relative
open Corner.Mix
open Read.Mix (direction norm_direction direction_unit direction_smul direction_tendsto expect_smul)
open Corner.Linear (cost FiniteAt Supported Recovers relative_spectral direction_read recovers)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain (score relative)
open UniqueCFT.Entropy.Kosaki (integrand)
open scoped Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M N A B F P Q Z : VonNeumannAlgebra H} {x y z u v Ω : H} {p q s t C D : ℝ}
    {Y V : H →L[ℂ] H}

private theorem operator_bound (hY : Y ∈ M.commutant) (hΩ : ‖Ω‖ = 1)
    (hC : ‖Y‖ ≤ Real.exp C) (hn : Y Ω ≠ 0) :
    FiniteAt M (direction (Y Ω)) Ω ∧
      cost M (direction (Y Ω)) Ω ≤ -Real.log ((‖Y Ω‖ / Real.exp C)^2) := by
  have hy := norm_pos_iff.mpr hn
  have he := Real.exp_pos C
  refine relative_part (by positivity) (norm_direction hn) hΩ fun a ha => ?_
  have h : ‖a (Y Ω)‖ ≤ Real.exp C * ‖a Ω‖ := by
    rw [← mul_apply_eq_comp,VonNeumannAlgebra.mem_commutant_iff.mp hY _ ha,mul_apply_eq_comp]
    exact (Y.le_opNorm _).trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))
  rw [direction_norm,div_pow,div_mul_div_comm,mul_comm (‖Y Ω‖ ^ 2),
    mul_div_mul_right _ _ (sq_pos_of_pos hy).ne',← div_pow]
  exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀' he).mpr h) _

theorem prepared (hΩ : ‖Ω‖ = 1) (hY : Y ∈ M.commutant) : Admissible M (Y Ω) Ω := by
  refine ⟨fun a ha he => ?_,fun hn => (operator_bound hY hΩ (C := Real.log (‖Y‖+1)) ?_ hn).1⟩
  · rw [← mul_apply_eq_comp,VonNeumannAlgebra.mem_commutant_iff.mp hY _ ha,
      mul_apply_eq_comp,he,map_zero]
  · rw [Real.exp_log (by positivity)]
    exact (lt_add_one _).le

private theorem log_bound {r : ℝ} (hr : 0 < r) (C : ℝ) :
    r^2 * -Real.log ((r / Real.exp C)^2) + r^2 ≤ (2*C+1)*r^2 + 2*r := by
  rw [Real.log_pow,Real.log_div hr.ne' (Real.exp_pos C).ne',Real.log_exp,Nat.cast_ofNat]
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hr)
  rw [Real.log_inv] at h
  have h' := mul_le_mul_of_nonneg_left h (sq_nonneg r)
  have he : r^2 * (r⁻¹ - 1) = r - r^2 := by field_simp
  rw [he] at h'
  linarith only [h',sq_nonneg r]

theorem prepared_bound (hΩ : ‖Ω‖ = 1) (hY : Y ∈ M.commutant) (hC : ‖Y‖ ≤ Real.exp C) :
    budget M (Y Ω) Ω ≤ (2*C+1)*‖Y Ω‖^2 + 2*‖Y Ω‖ := by
  by_cases hn : Y Ω = 0
  · simp [hn,budget,reading_zero]
  exact (add_le_add (mul_le_mul_of_nonneg_left
    (operator_bound hY hΩ hC hn).2 (sq_nonneg _)) le_rfl).trans (log_bound (norm_pos_iff.mpr hn) C)

theorem budget_smul (hp : 0 < p) (M : VonNeumannAlgebra H) (x Ω : H) :
    budget M ((p:ℂ) • x) Ω = p^2 * budget M x Ω := by
  rw [budget,budget,reading_smul _ _ _ hp,norm_smul,Complex.norm_real,
    Real.norm_of_nonneg hp.le,mul_pow,mul_add]

theorem budget_neg (M : VonNeumannAlgebra H) (x Ω : H) :
    budget M (-x) Ω = budget M x Ω := by
  have h : expect (direction (-x)) = expect (direction x) := by
    ext a
    simp [direction,expect_apply]
  rw [budget,budget,reading,reading,norm_neg,cost,cost,h]

theorem sum_bound (hm : Approximable M) (hΩ : ‖Ω‖ = 1)
    (hY : Y ∈ M.commutant) (hV : V ∈ M.commutant) :
    budget M (Y Ω + V Ω) Ω ≤ 6 * (budget M (Y Ω) Ω + budget M (V Ω) Ω) :=
  budget_add hm hΩ (prepared hΩ hY) (prepared hΩ hV)
    (prepared hΩ (add_mem hY hV)) (prepared hΩ (sub_mem hY hV))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Approx
