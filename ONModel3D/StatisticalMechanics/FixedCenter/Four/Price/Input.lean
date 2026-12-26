module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Price.Integrable
import Mathlib.Tactic

/-! A signed spin observable has a nonnegative price when all of its Gaussian
averages satisfy the prescribed lower bound. -/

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

theorem mix_raw (S : Finset T) (hY : Continuous Y) (hd : ∀ k, Continuous (d k)) (h t : ℝ)
    (ω : T → Bool) (x : S → ℝ) :
    mix S ν Y (raw h t d ω) x = ∑ k, source h t ω k * mix S ν Y (d k) x := by
  simp only [mix,raw,Finset.mul_sum,mul_left_comm (phi S _ _) (source h t ω _)]
  rw [integral_finsetSum _ (fun k _ => (integrable_weight S hY.measurable
    (compact_integrable (hd k)) x).const_mul (source h t ω k))]
  simp only [integral_const_mul]

theorem mix_target (S : Finset T) (hY : Continuous Y) (hG : Continuous G) (hD : Continuous D)
    (t L : ℝ) (x : S → ℝ) :
    mix S ν Y (target t L G D) x = 3*mix S ν Y G x + L*t*mix S ν Y D x := by
  unfold target
  rw [mix_add S hY.measurable ((compact_integrable hG).const_mul _)
    ((compact_integrable hD).const_mul _), mix_const_mul, mix_const_mul]

theorem Input.mix_raw_nonneg (a : Input ν Y h B G D d) (hh : 0 < h) (ht : 0 < t)
    (S : Finset T) (ω : T → Bool) (x : S → ℝ) :
    0 ≤ mix S ν Y (raw h t d ω) x := by
  rw [mix_raw S a.signal a.cont]
  exact Finset.sum_nonneg fun k _ => mul_nonneg
    (by unfold source; split <;> positivity) (a.lower S x k)

variable [DecidableEq T]

theorem Input.price_nonneg (a : Input ν Y h B G D d) (hh : 0 < h) (ht : 0 < t)
    (ω : T → Bool) (i j : T) : 0 ≤ price ν Y h t B d ω i j := by
  unfold price
  split
  · exact integral_nonneg (integrand_nonneg ht a.posB (a.mix_raw_nonneg hh ht _ _) _ _)
  exact le_rfl

theorem Input.integrable (a : Input ν Y h B G D d) (hh : 0 < h) (ht : 0 < t)
    (S : Finset T) (ω : T → Bool) (i j : S) :
    Integrable (integrand S ν Y t B (raw h t d ω) i j) :=
  integrable_integrand a.signal a.unit ht a.contB a.posB (continuous_raw a.cont _ _ _)
    (a.mix_raw_nonneg hh ht _ _) i j

omit [TopologicalSpace Ω] [CompactSpace Ω] [OpensMeasurableSpace Ω] [IsProbabilityMeasure ν] in
theorem price_eq (ν : Measure Ω) (Y : Ω → T → ℝ)
    (h t : ℝ) (B : Ω → ℝ) (d : T → Ω → ℝ) (ω : T → Bool) (i j : selected ω) :
    price ν Y h t B d ω i j =
      ∫ x, integrand (selected ω) ν Y t B (raw h t d ω) i j x := by
  rw [price, dite_eq_left (And.intro i.property j.property)]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Price
end
