module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Embed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Cost
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity

/-! Recover the unmarked sum on a common small parameter ball.
Keeping the support-size exponent makes the absolute estimate
summable over the connected sets containing a fixed site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open Finset
open Acceleration.Start (Operation Recipe)

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {l k m n : ℕ} {D : Operation G}

variable {P : Inputs V G} {R : Recipe V G H} {h : ℕ}
    {cut : ℕ → Submodule ℝ G} {C : ℝ}

def factor (C : ℝ) := 2*(2*Recipe.rate C)

theorem factor_nonneg (h : 1 ≤ C) : 0 ≤ factor C :=
  mul_nonneg zero_le_two (mul_nonneg zero_le_two (Recipe.rate_nonneg h))

def coeff (R : Recipe V G H) (P : Inputs V G) (z : ℝ × V) (n : ℕ) :=
  series R P n (fun _ => z)

theorem coeff_bound (hr : Registered R P h cut) (hc : Cost R P h C)
    (z : ℝ × V) (n : ℕ) : ‖coeff R P z n‖ ≤ (factor C*‖z‖)^n := by
  have hf := factor_nonneg hc.operation.one
  rcases lt_or_ge n h with hn|hn
  · rw [coeff,hr.order hn]
    simp only [_root_.zero_apply,norm_zero]
    positivity
  refine ((series R P n).le_opNorm (fun _ => z)).trans ?_
  rw [prod_const,card_univ,Fintype.card_fin,mul_pow]
  exact mul_le_mul_of_nonneg_right (hc.bound hn) (by positivity)

theorem absolute (hr : Registered R P h cut) (hc : Cost R P h C)
    {z : ℝ × V} (hz : factor C*‖z‖ ≤ 1/2) :
    Summable (fun n => ‖coeff R P z n‖) ∧
    (∑' n, ‖coeff R P z n‖) ≤ (factor C*‖z‖)^h * 2 := by
  have hf := mul_nonneg (factor_nonneg hc.operation.one) (norm_nonneg z)
  have he := summable_geometric_of_lt_one hf (lt_of_le_of_lt hz (by norm_num))
  have hs := he.of_nonneg_of_le (fun _ => norm_nonneg _) (coeff_bound hr hc z)
  refine ⟨hs,?_⟩
  rw [← hs.sum_add_tsum_nat_add h,sum_eq_zero
    (fun n hn => by rw [coeff,hr.order (mem_range.mp hn),_root_.zero_apply,norm_zero]),
    zero_add]
  have hh := (hasSum_geometric_two.mul_left ((factor C*‖z‖)^h))
  refine (((summable_nat_add_iff h).mpr hs).tsum_le_tsum ?_ hh.summable).trans_eq hh.tsum_eq
  intro n
  refine (coeff_bound hr hc z _).trans ?_
  rw [add_comm n h,pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hf hz _) (pow_nonneg hf _)

theorem unmarked_sum {ι A : Type} [Fintype ι] [NormedAddCommGroup A] [NormedSpace ℝ A]
    {Q : Recipe V A H} {L : G →L[ℝ] A} {P : ι → Inputs V A}
    (he : Embeds R Q L) (hp : Clears P Q) (z : ℝ × V) {x : ι → H}
    (h : ∀ i, HasSum (coeff Q (P i) z) (x i)) :
    HasSum (fun n => R.series n (fun _ => z)) (∑ i, x i) := by
  refine (hasSum_sum (s := univ) (fun i _ => h i)).congr_fun fun n => ?_
  exact (hp.unmarked he n z.1 z.2).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
