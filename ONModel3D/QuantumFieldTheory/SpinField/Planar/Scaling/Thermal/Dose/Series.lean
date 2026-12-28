module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Forest
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Reweight
public import ONModel3D.StatisticalMechanics.PhaseDiagram.BondReading
public import Mathlib.RingTheory.PowerSeries.Basic
import ONModel3D.StatisticalMechanics.LeeYang.ExpIntegral
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! The renormalized magnetic quotient for a compact thermal table.
The same vacuum series multiplies the numerator and denominator. Cross
multiplication cancels it coefficientwise, so no bound on the vacuum
series by itself is needed, even as the lattice spacing tends to zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose

open Filter MeasureTheory PowerSeries
open OrderedPhase.Longitudinal (reweight integral_reweight integral_weight_pos)
open Exclusion (majorant summable_majorant)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {V F : SpinConfiguration 2 → ℝ} {t C c : ℝ} {A P Q : PowerSeries ℝ}

/-- Each coefficient is a finite-order critical expectation. -/
def source (ν : ProbabilityMeasure (SpinConfiguration 2))
    (V F : SpinConfiguration 2 → ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => (∫ σ, V σ ^ n * F σ ∂ν.toMeasure) / n.factorial

def term (P : PowerSeries ℝ) (t : ℝ) (n : ℕ) : ℝ := t ^ n * coeff n P

def value (P : PowerSeries ℝ) (t : ℝ) : ℝ := ∑' n, term P t n

theorem source_zero (ν : ProbabilityMeasure (SpinConfiguration 2))
    (V F : SpinConfiguration 2 → ℝ) :
    constantCoeff (source ν V F) = ∫ σ, F σ ∂ν.toMeasure := by
  rw [← coeff_zero_eq_constantCoeff_apply, source, coeff_mk]
  simp

theorem hasSum_source (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hV : Continuous V) (hF : Continuous F) (t : ℝ) :
    HasSum (term (source ν V F) t) (∫ σ, F σ * Real.exp (t * V σ) ∂ν.toMeasure) := by
  have h := Complex.hasSum_re (StatisticalMechanics.LeeYang.hasSum_exp_integral ν.toMeasure
    (W := fun σ => F σ) (V := fun σ => V σ)
    (Complex.continuous_ofReal.comp hF) (Complex.continuous_ofReal.comp hV) t)
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
    integral_complex_ofReal, Complex.ofReal_re] at h
  simp_rw [mul_comm (F _) (Real.exp _)]
  exact h.congr_fun fun n => by rw [term, source, coeff_mk, div_mul_eq_mul_div, mul_div_assoc]

private theorem product (hp : Summable (term P t)) (hq : Summable (term Q t)) :
    value P t * value Q t = value (P * Q) t := by
  rw [value, value, value, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    hp.norm hq.norm]
  refine tsum_congr fun n => ?_
  rw [term, coeff_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [term, term, ← Finset.mem_antidiagonal.mp hk, pow_add]
  ring

/-- The exact Gibbs quotient is recovered even if we know estimates
only after the vacuum subtraction. -/
theorem quotient (hV : Continuous V) (hF : Continuous F)
    (hn : Summable (term (A * source ν V F) t))
    (hd : Summable (term (A * source ν V 1) t))
    (h0 : value (A * source ν V 1) t ≠ 0) :
    (∫ σ, F σ ∂(reweight ν (W := fun σ => Real.exp (t * V σ))
      (continuous_const.mul hV).rexp (fun _ => Real.exp_pos _)).toMeasure) =
      value (A * source ν V F) t / value (A * source ν V 1) t := by
  have hN := hasSum_source ν hV hF t
  have hD := hasSum_source ν hV (F := 1) continuous_const t
  simp only [Pi.one_apply, one_mul] at hD
  have hpos : 0 < ∫ σ, Real.exp (t * V σ) ∂ν.toMeasure :=
    integral_weight_pos ν (continuous_const.mul hV).rexp fun _ => Real.exp_pos _
  rw [integral_reweight, div_eq_div_iff hpos.ne' h0, ← hN.tsum_eq, ← hD.tsum_eq]
  change value (source ν V F) t * _ = _ * value (source ν V 1) t
  rw [product hN.summable hd, product hn hD.summable, mul_left_comm, ← mul_assoc]

/-- The forest constants may depend on the size of the fixed support. -/
def tail (C c : ℝ) : ℝ := ∑' n : ℕ, majorant C c (n+1)

theorem tail_nonneg (hC : 0 < C) (c : ℝ) : 0 ≤ tail C c := by
  exact tsum_nonneg fun n => by unfold majorant; positivity

theorem series_bound (hC : 0 < C) (hc : 0 < c)
    (hb : ∀ n, ‖coeff n P‖ ≤ majorant C c n) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Summable (term P t) ∧ |value P t - constantCoeff P| ≤ t * tail C c := by
  have h (j n : ℕ) : ‖t ^ n * coeff j P‖ ≤ majorant C c j := by
    rw [norm_mul, Real.norm_of_nonneg (pow_nonneg ht.1 n)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ht.1 ht.2)).trans (hb j)
  have hs : Summable (term P t) :=
    (summable_majorant hC hc).of_norm_bounded fun n => h n n
  refine ⟨hs,?_⟩
  rw [value,hs.tsum_eq_zero_add,term,pow_zero,one_mul,coeff_zero_eq_constantCoeff_apply,
    add_sub_cancel_left]
  have hi := (summable_nat_add_iff 1).mpr (summable_majorant hC hc)
  have hm : Summable (fun n : ℕ => ‖t ^ n * coeff (n+1) P‖) :=
    hi.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => h (n+1) n)
  simp only [term, pow_succ', mul_assoc, tsum_mul_left, abs_mul, abs_of_nonneg ht.1]
  refine mul_le_mul_of_nonneg_left ?_ ht.1
  rw [← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hm).trans (hm.tsum_le_tsum (fun n => h (n+1) n) hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose
end
