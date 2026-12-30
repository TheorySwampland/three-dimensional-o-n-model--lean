module

public import UniqueCFT.Entropy.Kosaki.Envelope
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An integrable envelope for the variational integrand in the
presence of exterior preparation. On the nth logarithmic interval
use the preparation with cost 64^n. Its squared error is multiplied
by a logarithmic width of order 64^n. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Dual

open Filter MeasureTheory Real Set
open UniqueCFT.Entropy.Kosaki (integrand envelope integrableOn_envelope integrand_le_envelope)
open scoped Topology

variable {A t : ℝ}

def candidate (A : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  exp (2*64^n) + (A*(1/32)^n)^2 * t⁻¹

def majorant (A t : ℝ) : ℝ :=
  min (1/t - 1/(1+t)) (⨅ n, candidate A n t)

private def cut (n : ℕ) : ℝ := exp (-(4*64^n))

private def band (n : ℕ) : Set ℝ := Ioc (cut (n+1)) (cut n)

private theorem cut_pos (n : ℕ) : 0 < cut n := exp_pos _

private theorem cut_mono (n : ℕ) : cut (n+1) ≤ cut n := by
  unfold cut
  rw [exp_le_exp,pow_succ]
  linarith only [show 0 < (64:ℝ)^n by positivity]

private theorem cover : Ioc 0 (cut 0) ⊆ ⋃ n, band n := by
  intro t ht
  have hu : Tendsto cut atTop (𝓝 0) := tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<64)).const_mul_atTop
      (by norm_num : (0:ℝ)<4))
  have he : ∃ n, cut n < t := (hu.eventually_lt_const ht.1).exists
  have hs := Nat.find_spec he
  rcases h : Nat.find he with _ | n
  · rw [h] at hs
    exact (not_lt.mpr ht.2 hs).elim
  · rw [h] at hs
    exact mem_iUnion.mpr ⟨n,hs,le_of_not_gt (Nat.find_min he (show n < Nat.find he by omega))⟩

private theorem measurable_majorant (A : ℝ) : Measurable (majorant A) := by
  unfold majorant candidate
  exact Measurable.min (by fun_prop) (.iInf fun _ => by fun_prop)

private theorem small (A : ℝ) (n : ℕ) (ht : 0 < t) :
    ‖majorant A t‖ ≤ candidate A n t := by
  have h (k : ℕ) : 0 ≤ candidate A k t := by unfold candidate; positivity
  have hm : 0 ≤ majorant A t := le_min
    (sub_nonneg.mpr (one_div_le_one_div_of_le ht (le_add_of_nonneg_left zero_le_one)))
    (le_ciInf h)
  rw [Real.norm_of_nonneg hm]
  exact (min_le_right ..).trans (ciInf_le (show BddBelow (range fun k => candidate A k t) from
    ⟨0,by rintro _ ⟨k,rfl⟩; exact h k⟩) n)

private theorem integrable_candidate (A : ℝ) (n : ℕ) :
    IntegrableOn (candidate A n) (band n) := by
  have hc : ContinuousOn (candidate A n) (Icc (cut (n+1)) (cut n)) :=
    continuousOn_const.add (continuousOn_const.mul (continuousOn_id.inv₀ fun t ht =>
      (lt_of_lt_of_le (cut_pos _) ht.1).ne'))
  exact (hc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

private theorem charge (A : ℝ) (n : ℕ) :
    (∫ t in band n, candidate A n t) ≤ exp (-1)^n + 252*A^2*(1/16)^n := by
  have hi : IntervalIntegrable (fun t : ℝ => t⁻¹) volume (cut (n+1)) (cut n) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (cut_mono n)]
    exact continuousOn_id.inv₀ fun _ ht => ((cut_pos _).trans_le ht.1).ne'
  unfold band candidate
  rw [← intervalIntegral.integral_of_le (cut_mono n),
    intervalIntegral.integral_add intervalIntegrable_const (hi.const_mul _),
    intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul,
    integral_inv_of_pos (cut_pos _) (cut_pos _),log_div (cut_pos _).ne' (cut_pos _).ne']
  refine add_le_add ?_ (le_of_eq ?_)
  · refine (mul_le_mul_of_nonneg_right (sub_le_self _ (cut_pos _).le) (exp_pos _).le).trans ?_
    rw [cut,← exp_add,← exp_natCast_mul,exp_le_exp]
    have hn : (n:ℝ) ≤ 64^n := by
      exact_mod_cast (show n < 2^n from Nat.lt_two_pow_self).le.trans
        (Nat.pow_le_pow_left (by decide : 2 ≤ 64) _)
    linarith only [hn,Nat.cast_nonneg (α := ℝ) n]
  · rw [cut,cut,log_exp,log_exp,pow_succ]
    have he : (((1:ℝ)/32)^n)^2 * 64^n = (1/16)^n := by
      rw [← pow_mul,mul_comm n,pow_mul,← mul_pow]
      norm_num
    rw [← he]
    ring

private theorem integrable_band (A : ℝ) (n : ℕ) : IntegrableOn (majorant A) (band n) :=
  (integrable_candidate A n).mono' (measurable_majorant A).aestronglyMeasurable <| by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact small A n ((cut_pos _).trans ht.1)

theorem integrable_majorant (A : ℝ) : IntegrableOn (majorant A) (Ioi 0) := by
  have hb := integrable_band A
  have h₁ := summable_geometric_of_lt_one (exp_pos (-1)).le (exp_lt_one_iff.mpr (by norm_num))
  have h₂ := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/16)
    (by norm_num)).mul_left (252*A^2)
  have hi : IntegrableOn (majorant A) (⋃ n, band n) := by
    refine integrableOn_iUnion_of_summable_integral_norm hb
      (Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) ?_ (h₁.add h₂))
    intro n
    refine (integral_mono_ae (hb n).norm (integrable_candidate A n) ?_).trans (charge A n)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact small A n ((cut_pos _).trans ht.1)
  rw [← Ioc_union_Ioi_eq_Ioi (cut_pos 0).le,integrableOn_union]
  refine ⟨hi.mono_set cover,?_⟩
  have hi' := (integrableOn_envelope (1/cut 0)).mono_set (Ioi_subset_Ioi (cut_pos 0).le)
  refine hi'.mono_nonneg (measurable_majorant A).aestronglyMeasurable ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' := (cut_pos _).trans (show cut 0 < t from ht)
    exact le_min (sub_nonneg.mpr (one_div_le_one_div_of_le ht'
      (le_add_of_nonneg_left zero_le_one))) (le_ciInf fun n => by unfold candidate; positivity)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (min_le_left ..).trans (integrand_le_envelope (G := fun t => 1/t)
      ((cut_pos 0).trans ht) (one_div_le_one_div_of_le (cut_pos 0) (le_of_lt ht)) le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Dual
