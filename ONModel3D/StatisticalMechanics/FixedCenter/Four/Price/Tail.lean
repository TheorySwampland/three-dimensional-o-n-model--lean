module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Price.Residual
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Chance.Result
import Mathlib.Tactic

/-! Averaging the source excess under the full Gaussian record. At fixed
record coordinates every coefficient is independent of the Bernoulli choices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Price

open MeasureTheory Noise

variable {T Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {S R : Finset T}
  {Y : Ω → T → ℝ} {B G D F : Ω → ℝ} {d : T → Ω → ℝ} {C L p h t : ℝ}

variable [Fintype T]

open Chance (source both selected)
variable [TopologicalSpace Ω] [CompactSpace Ω] [OpensMeasurableSpace Ω]
  [IsProbabilityMeasure ν]

variable {b g e : (T → Bool) → Ω → ℝ}

open Finset
variable [DecidableEq T]

open Moderate (coin)

omit [DecidableEq T] in
theorem Input.excess_le (a : Input ν Y h B G D d) (t L : ℝ) (ω : T → Bool)
    (S : Finset T) (x : S → ℝ) :
    max (mix S ν Y (offset h t L G D d ω) x) 0 ≤
      Chance.excess h t L (mix S ν Y D x) (fun k => mix S ν Y (d k) x) ω := by
  have hx : mix S ν Y (offset h t L G D d ω) x =
      mix S ν Y (raw h t d ω) x - mix S ν Y (target t L G D) x :=
    mix_sub S a.signal.measurable (compact_integrable (continuous_raw a.cont h t ω))
      (compact_integrable (continuous_target a.contG a.contD t L)) x
  rw [hx,mix_raw S a.signal a.cont,mix_target S a.signal a.contG a.contD]
  unfold Chance.excess
  exact max_le_max (sub_le_sub_left (by linarith only [a.sum S x]) _) le_rfl

theorem Input.weighted_sum (a : Input ν Y h B G D d)
    (hp : 0 < p) (hp' : p ≤ 1/2) (hh : 0 < h) (ht : h = p*t) (hL : 8 ≤ L)
    (i j : T) (x : ↥(univ : Finset T) → ℝ) :
    (∑ ω, coin p ω * weighted univ ν Y t (offset h t L G D d (both ω i j)) (atFull i) (atFull j) x)
      ≤ Real.exp (-L/2) * (mark (atFull i) (atFull j) x * mix univ ν Y D x) := by
  have ht' := pos_of_mul_pos_right (hh.trans_eq ht) hp.le
  have hn := mix_nonneg univ ν Y a.posD x
  have hb := Chance.excess_le hp hp' hh ht hL hn (fun k => mix univ ν Y (d k) x)
    (a.lower univ x) (a.upper univ x) i j
  have ha := (sum_le_sum (s := univ) fun ω _ =>
    mul_le_mul_of_nonneg_left (a.excess_le t L (both ω i j) univ x)
      (Moderate.Variance.coin_nonneg hp.le (by linarith only [hp']) ω)).trans hb
  let m := mark (atFull i) (atFull j) x
  have hm : 0 < m := mark_pos _ _ _
  simp only [weighted, ← mul_div_assoc, mul_left_comm (coin p _) (mark _ _ _),
    ← sum_div, ← Finset.mul_sum]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha hm.le) ht'.le).trans_eq ?_
  unfold m
  field_simp

theorem Input.weighted_average (a : Input ν Y h B G D d)
    (hp : 0 < p) (hp' : p ≤ 1/2) (hh : 0 < h) (ht : h = p*t) (hL : 8 ≤ L) (i j : T) :
    (∑ ω, coin p ω * ∫ x, weighted univ ν Y t
      (offset h t L G D d (both ω i j)) (atFull i) (atFull j) x) ≤
      factor * (Real.exp (-L/2) * ∫ σ, D σ ∂ν) := by
  have hi (ω) := (weighted_integrable (ν := ν) univ a.signal a.unit t
    (a.cont_offset t L (both ω i j)) (atFull i) (atFull j)).const_mul (coin p ω)
  have hm := mark_test a.unit (atFull i) (atFull j)
  have hf := compact_integrable (ν := ν) a.contD
  have hu := (hm.integrable_mix a.signal.measurable hf).const_mul (Real.exp (-L/2))
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ (fun ω _ => hi ω)]
  refine (integral_mono (integrable_finsetSum _ (fun ω _ => hi ω))
    hu (a.weighted_sum hp hp' hh ht hL i j)).trans ?_
  simp only [integral_const_mul]
  rw [mul_left_comm factor]
  exact mul_le_mul_of_nonneg_left (hm.integral_mix_le a.signal.measurable hf a.posD)
    (Real.exp_pos _).le

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Price
end
