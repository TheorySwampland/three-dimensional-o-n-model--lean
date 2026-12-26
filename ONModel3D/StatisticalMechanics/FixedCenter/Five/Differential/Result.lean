module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Differential.Budget
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Differential.Conditional
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Differential.Cutoff
import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Compact
import Mathlib.Tactic.Positivity

/-! The exceptional event of heat.md (2), on the ordered transport plan.
Large displacements use the original cost. The remaining large ratios use
the differential budget (7) and the conditional density bound of slope.md. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Differential

open MeasureTheory Set Transport Heat
open Slope (density)
open Split (Box Weight law)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ι → ℝ}
  {ν : Measure (ι → ℝ)} {π : Measure ((ι → ℝ) × (ι → ℝ))}
  {p q : (ι → ℝ) → ℝ} {L H : (ι → ℝ) → (ι → ℝ)} {c : ℝ → ℝ} {h C L₀ : ℝ}

local notation "E" => (ι → ℝ)
local notation "U" => Icc (0 : ℝ) 1

theorem small_le (hd : Box d) (hp : Weight d p) (hq : HasDensity (Icc 0 d) q ν)
    (hπ : IsPlan (law d p) ν π) (hord : ∀ᵐ z ∂π, z.2 ≤ z.1) (hr : Regular (Icc 0 d) c π)
    (hc : RegularCost c L₀) (hh : 0 < h) (hflat : ∀ t ∈ Icc 0 h, deriv (deriv c) t = 1)
    (hi : Integrable (debit c π) π) (hC : 0 ≤ C)
    (hL : ∀ x ∈ Icc 0 d, ∀ i, 0 ≤ L x i) (hH : ∀ x ∈ Icc 0 d, ∀ i, 0 ≤ H x i)
    (hLI : ∀ i, Integrable (fun x => L x i) (law d p))
    (hHI : ∀ i, Integrable (fun x => H x i) (law d p))
    (hb : ∀ x ∈ Icc 0 d, ∀ i, ∀ v ∈ U, ∀ w ∈ U, density d p x i v ≤
      C * (density d p x i w + L x i * v + H x i)) :
    (∫ z, ∑ i, small h (z.1 i) (z.2 i) ∂π) ≤
      4 * C * (∫ z, debit c π z ∂π) +
        C * ∫ x, ∑ i, (L x i * min 1 (h / d i) ^ 2 + H x i) ∂law d p := by
  have := hp.prob hd
  let A (i : ι) (x : E) := small h (x i) (Transport.target π x i)
  let B (i : ι) (x : E) := shortfall h (x i) (jac (Transport.target π) x i i)
  let D (i : ι) (x : E) := L x i * min 1 (h / d i) ^ 2 + H x i
  have hA (i : ι) : Integrable (A i) (law d p) := integrable_small h (measurable_pi_apply i)
    ((measurable_pi_apply i).comp hr.target.measurable)
  have hB (i : ι) : Integrable (B i) (law d p) :=
    integrable_target_shortfall h hd hp hπ hr hc.toSmooth i
  have hD (i : ι) : Integrable (D i) (law d p) := ((hLI i).mul_const _).add (hHI i)
  have h1 : (∫ x, ∑ i, A i x ∂law d p) ≤ 4 * C * (∫ x, ∑ i, B i x ∂law d p) +
      C * ∫ x, ∑ i, D i x ∂law d p := by
    rw [integral_finsetSum _ (fun i _ => hA i), integral_finsetSum _ (fun i _ => hB i),
      integral_finsetSum _ (fun i _ => hD i), Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ =>
      conditional_ratio hd hp hπ hr hc.toSmooth hh i hC (fun x hx => hL x hx i)
        (fun x hx => hH x hx i) (hLI i) (hHI i) (fun x hx => hb x hx i)
  have hAs : Integrable (fun x => ∑ i, A i x) (law d p) := integrable_finsetSum _ fun i _ => hA i
  have hBs : Integrable (fun x => ∑ i, B i x) (law d p) := integrable_finsetSum _ fun i _ => hB i
  rw [← hπ.integral_fst hAs.aestronglyMeasurable, ← hπ.integral_fst hBs.aestronglyMeasurable] at h1
  have he : (∫ z, ∑ i, small h (z.1 i) (z.2 i) ∂π) = ∫ z, ∑ i, A i z.1 ∂π := by
    refine integral_congr_ae ?_
    filter_upwards [hr.ae] with z hz
    simp only [A, hz.1]
  have h2 : (∫ z, ∑ i, B i z.1 ∂π) ≤ ∫ z, debit c π z ∂π := by
    refine integral_mono_ae (hπ.integrable_fst hBs) hi ?_
    filter_upwards [ae_shortfall_le hq hπ hord hr hc.toSmooth hflat] with z hz
    exact Finset.sum_le_sum fun i _ => hz i
  exact he.trans_le (h1.trans (add_le_add_left (mul_le_mul_of_nonneg_left h2 (by positivity)) _))

/-- The expected number of exceptional coordinates in a single split. -/
theorem exception_le (hd : Box d) (hp : Weight d p) (hq : HasDensity (Icc 0 d) q ν)
    (hπ : IsPlan (law d p) ν π) (hord : ∀ᵐ z ∂π, z.2 ≤ z.1) (hr : Regular (Icc 0 d) c π)
    (hc : RegularCost c L₀) (hh : 0 < h) (hflat : ∀ t ∈ Icc 0 h, deriv (deriv c) t = 1)
    (hi : Integrable (debit c π) π) (hC : 0 ≤ C)
    (hL : ∀ x ∈ Icc 0 d, ∀ i, 0 ≤ L x i) (hH : ∀ x ∈ Icc 0 d, ∀ i, 0 ≤ H x i)
    (hLI : ∀ i, Integrable (fun x => L x i) (law d p))
    (hHI : ∀ i, Integrable (fun x => H x i) (law d p))
    (hb : ∀ x ∈ Icc 0 d, ∀ i, ∀ v ∈ U, ∀ w ∈ U, density d p x i v ≤
      C * (density d p x i w + L x i * v + H x i)) :
    (∫ z, ∑ i, if h ≤ z.1 i - z.2 i ∨ 2 * z.2 i < z.1 i then (1:ℝ) else 0 ∂π) ≤
      8 / h ^ 2 * (∫ z, cost c z ∂π) + 4 * C * (∫ z, debit c π z ∂π) +
        C * ∫ x, ∑ i, (L x i * min 1 (h / d i) ^ 2 + H x i) ∂law d p := by
  have := hp.prob hd
  have := hπ.probability
  have h1 := small_le hd hp hq hπ hord hr hc hh hflat hi hC hL hH hLI hHI hb
  have h2 := hπ.integrable isCompact_Icc ((hp.hasDensity hd).ae_mem measurableSet_Icc)
    (hq.ae_mem measurableSet_Icc) (continuous_cost hc.contDiff.continuous).continuousOn
  have h3 : Integrable (fun z => ∑ i, small h (z.1 i) (z.2 i)) π :=
    integrable_finsetSum _ fun i _ => integrable_small h
      ((measurable_pi_apply i).comp measurable_fst) ((measurable_pi_apply i).comp measurable_snd)
  refine le_trans (b := ∫ z, 8 / h ^ 2 * cost c z + ∑ i, small h (z.1 i) (z.2 i) ∂π) ?_ ?_
  · refine integral_mono_of_nonneg (ae_of_all _ fun z =>
      Finset.sum_nonneg fun i _ => ite_nonneg zero_le_one le_rfl)
        ((h2.const_mul _).add h3) (ae_of_all _ fun z => ?_)
    simp only [cost, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => exception_point hc hh hflat _ _
  · rw [integral_add (h2.const_mul _) h3, integral_const_mul, add_assoc]
    exact add_le_add_right h1 _

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Differential
end
