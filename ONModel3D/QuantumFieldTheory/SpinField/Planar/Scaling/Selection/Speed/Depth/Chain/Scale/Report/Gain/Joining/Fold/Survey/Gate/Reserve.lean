module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Discount

/-! An additive error in each forecast expands only the per-position rate. The geometric normalization is unchanged even for the empty subset. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Gate

open Finset MeasureTheory Real
open Frontier (Bounded reading moment)
open Precision.Forest (value)
open Precision.Portion (UnitTest Moment Inward ratio excess)
open scoped Classical ENNReal

variable {Ω I : Type} [MeasurableSpace Ω] {μ : Measure Ω} {d α β κ : ℝ}
    {X A H : I → Ω → ℝ} {level : I → ℕ}

theorem bill_finite [IsFiniteMeasure μ] (ha : 0 ≤ α)
    (hg : ∀ i, Bounded (X i)) (hm : Moment μ X β) :
    Moment μ (fun i => bill α (X i)) (2*α + β) := by
  intro S
  let c := 2*α
  have hc : 0 ≤ c := mul_nonneg zero_le_two ha
  have h (i) : UnitTest (X i) := ⟨(hg i).measurable,(hg i).lower,(hg i).upper⟩
  let v (T : Finset I) (x : Ω) := c^T.card * (∏ i ∈ S \ T, X i) x
  have hi : ∀ T ∈ S.powerset, Integrable (v T) μ := fun T _ =>
    (UnitTest.prod h (S \ T)).integrable.const_mul _
  have hh (i) : UnitTest (bill α (X i)) :=
    let u := bounded_bill ha (hg i)
    ⟨u.measurable,u.lower,u.upper⟩
  calc
    _ ≤ ∫ x, ∑ T ∈ S.powerset, v T x ∂μ := by
      refine integral_mono (UnitTest.prod hh S).integrable (integrable_finsetSum _ hi) ?_
      intro x
      change (∏ i ∈ S, bill α (X i)) x ≤ ∑ T ∈ S.powerset, v T x
      rw [Finset.prod_apply]
      simp only [v,Finset.prod_apply]
      refine le_trans (b := ∏ i ∈ S, (c + X i x))
        (prod_le_prod₀ (fun i _ => (hh i).nonneg x) (fun i _ => min_le_right _ _)) ?_
      rw [prod_add]
      simp only [prod_const,le_refl]
    _ = ∑ T ∈ S.powerset, ∫ x, v T x ∂μ := integral_finsetSum S.powerset hi
    _ ≤ ∑ T ∈ S.powerset, c^T.card * β^(S \ T).card := by
      refine sum_le_sum fun T _ => ?_
      rw [show v T = (fun x => c^T.card * (∏ i ∈ S \ T, X i) x) from rfl,integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hm _) (pow_nonneg hc _)
    _ = (c+β)^S.card := by
      simpa only [prod_const] using (prod_add (fun _ => c) (fun _ => β) S).symm

theorem discount_mismatch [IsProbabilityMeasure μ] (hd : 0 ≤ d)
    (hx : ∀ i, UnitTest (X i)) (hA : ∀ i, UnitTest (A i)) (hH : ∀ i, UnitTest (H i))
    (hk : 0 < κ) (hl : ∀ i ω, κ ≤ H i ω) (ha : 0 < α) (hb : 0 < β)
    (hr : Inward μ (ratio (Precision.Portion.excess X A) H) level)
    (hu : Moment (discount μ d) A (α^2)) (hv : Moment (discount μ d) H (β^4)) :
    Moment (discount μ d) X (α+β) := by
  have ht := Precision.Portion.excess_test hx hA
  refine Precision.Portion.combine ha hb hA ht hx ?_ hu
    (discount_recover hd ht hH hk hl (pow_pos hb 2) hr ?_)
  · intro i ω
    rw [add_comm,← sub_le_iff_le_add]
    exact le_max_left _ _
  rw [← pow_mul]
  exact hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Gate
end
