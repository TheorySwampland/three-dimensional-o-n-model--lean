module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Price.Main
import Mathlib.Tactic

/-! Only the positive residual needs the full Gaussian observation. It is
lifted while retaining the same exponential weights at both endpoints. -/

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

def offset (h t L : ℝ) (G D : Ω → ℝ) (d : T → Ω → ℝ) (ω : T → Bool) (σ : Ω) :=
  raw h t d ω σ - target t L G D σ

def weighted (S : Finset T) (ν : Measure Ω) (Y : Ω → T → ℝ) (t : ℝ)
    (F : Ω → ℝ) (i j : S) (x : S → ℝ) :=
  mark i j x * max (mix S ν Y F x) 0 / t

def atFull (i : T) : (univ : Finset T) := ⟨i, mem_univ _⟩

theorem weighted_integrable (S : Finset T) (hY : Continuous Y) (hu : ∀ σ k, |Y σ k| ≤ 1)
    (t : ℝ) (hf : Continuous F) (i j : S) :
    Integrable (weighted S ν Y t F i j) :=
  ((mark_test hu i j).integrable_positive hY.measurable (compact_integrable hf)).div_const _

theorem weighted_le (S : Finset T) (hY : Continuous Y) (hu : ∀ σ k, |Y σ k| ≤ 1)
    (ht : 0 < t) (hf : Continuous F) (i j : S) :
    (∫ x, weighted S ν Y t F i j x) ≤ ∫ x, weighted univ ν Y t F (atFull i) (atFull j) x := by
  unfold weighted
  rw [integral_div,integral_div]
  exact div_le_div_of_nonneg_right
    ((mark_test hu i j).positive_le hY.measurable (compact_integrable hf)
      (subset_univ S)) ht.le

omit [DecidableEq T] [CompactSpace Ω] [OpensMeasurableSpace Ω] [IsProbabilityMeasure ν] in
theorem Input.cont_offset (a : Input ν Y h B G D d) (t L : ℝ) (ω : T → Bool) :
    Continuous (offset h t L G D d ω) :=
  (continuous_raw a.cont h t ω).sub (continuous_target a.contG a.contD t L)

theorem Input.split_le (a : Input ν Y h B G D d) (hh : 0 < h) (ht : 0 < t) (hL : 8 ≤ L)
    (R : Finset T) (ω : T → Bool) (i j : R) :
    (∫ x, integrand R ν Y t B (raw h t d ω) i j x) ≤
      (∫ x, integrand R ν Y t B (target t L G D) i j x) +
        ∫ x, weighted univ ν Y t (offset h t L G D d ω) (atFull i) (atFull j) x := by
  have hc := continuous_target a.contG a.contD t L
  have hp := target_nonneg ht hL a.posG a.posD
  have h₁ := integrable_integrand (ν := ν) a.signal a.unit ht a.contB a.posB hc
    (mix_nonneg R ν Y hp) i j
  have h₂ := weighted_integrable (ν := ν) R a.signal a.unit t (a.cont_offset t L ω) i j
  refine le_trans ?_ (add_le_add le_rfl
    (weighted_le R a.signal a.unit ht (a.cont_offset t L ω) i j))
  rw [← integral_add h₁ h₂]
  refine integral_mono (a.integrable hh ht R ω i j) (h₁.add h₂) (fun x => ?_)
  have hv := J_excess ht (mix_nonneg R ν Y a.posB x) (a.mix_raw_nonneg hh ht R ω x)
    (mix_nonneg R ν Y hp x)
  have hx : mix R ν Y (offset h t L G D d ω) x =
      mix R ν Y (raw h t d ω) x - mix R ν Y (target t L G D) x :=
    mix_sub R a.signal.measurable (compact_integrable (continuous_raw a.cont h t ω))
      (compact_integrable hc) x
  simp only [weighted,hx,integrand,mark]
  rw [mul_div_assoc, ← mul_add (Real.exp _)]
  exact mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Price
end
