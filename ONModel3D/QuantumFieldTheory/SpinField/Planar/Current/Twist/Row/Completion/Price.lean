module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Completion.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Suffix.Transfer

/-! The maximum of a tilted susceptibility over the past selects
a global record. The step estimate propagates the record price
to the terminal radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Completion

open MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open NonGaussian.Budget (record_zero)
open Region.Interval (value value_ge)
open Region.Suffix (Bound logPrice)

variable {l : ℕ} {α θ C : ℝ}

theorem Step.price (h : Step l α θ C) (hl : 4 ≤ l)
    (hθ : 0 < θ) (hb : Bound l α) : ∃ D : ℝ, ∀ i, logPrice l i ≤ D := by
  obtain ⟨A,hA⟩ := hb
  refine ⟨max 0 (Real.logb 2 2 + A + C),fun i => ?_⟩
  have hl' : 1 ≤ l := by omega
  have hv := value_ge hl' i
  rcases hv.eq_or_lt with he|he
  · rw [logPrice,← he,Real.logb_one]
    exact le_max_left ..
  obtain ⟨j,_,hji,hj,hi⟩ := (record_zero mass (1+3*α)).select (Nat.zero_le i)
  let K := (value l i + 1)/2
  have hK : 0 < K := by unfold K; positivity
  have hw : Supported l i K := Region.half_witness hl' he
  have hh := h hji hK (by unfold K; linarith only [hv]) hw
  have hp : logPrice l i ≤ Real.logb 2 (2*K) :=
    Real.logb_le_logb_of_le one_lt_two (zero_lt_one.trans_le hv)
      (by unfold K; linarith only)
  rw [Real.logb_mul two_ne_zero hK.ne'] at hp
  refine le_trans ?_ (le_max_right ..)
  linarith only [hp,hh,hA j hj,mul_nonpos_of_nonneg_of_nonpos hθ.le (sub_nonpos.mpr hi)]

theorem uniform (hl : 4 ≤ l) (h : ∀ α : ℝ, 0 < α → α < 1/2 → Bound l α) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ s : ℕ, 1 ≤ s → Region.price l s ≤ K := by
  obtain ⟨α,θ,C,hα,hα',hθ,_,hs⟩ := step hl
  obtain ⟨D,hD⟩ := hs.price hl hθ (h α hα (by linarith))
  exact Region.Suffix.dyadic hl hl hD

theorem singleRoot {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) (h : ∀ α : ℝ, 0 < α → α < 1/2 → Bound 4 α) :
    SingleRoot ν := by
  obtain ⟨K,_,hK⟩ := uniform le_rfl h
  exact Region.Suffix.of_price hν le_rfl hK

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Completion
