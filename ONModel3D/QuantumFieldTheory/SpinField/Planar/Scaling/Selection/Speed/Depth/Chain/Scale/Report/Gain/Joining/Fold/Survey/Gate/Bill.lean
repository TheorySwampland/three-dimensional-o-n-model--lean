module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Inward

/-! Pay two uniform errors and the alarm on the second conditional sample. The latter is a bounded function of the shorter record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Gate

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open Frontier (Bounded Reads alarm bounded_alarm)
open Sweep (Census Rate Runs kept kept_bounded)
open Precision.Forest (value)
open Precision.Portion (UnitTest ratio excess Moment Inward)
open scoped Classical ProbabilityTheory

variable {W I : Type} [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
    {Λ : Finset Site} {w : Weight Λ W}

variable {D F : Evidence W} {X Y Z : (Pattern 2 Λ × W) → ℝ} {ε κ η δ α β : ℝ}

section

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} {g : I → Ω → ℝ}

def bill (δ : ℝ) (f : Ω → ℝ) (x : Ω) := min 1 (2*δ + f x)

theorem bounded_bill (hd : 0 ≤ δ) (hf : Bounded f) :
    Bounded (bill δ f) :=
  ⟨measurable_const.min (measurable_const.add hf.measurable),
    fun x => le_min zero_le_one (add_nonneg (mul_nonneg zero_le_two hd) (hf.lower x)),
    fun _ => min_le_left _ _⟩

theorem bill_floor (hd : 0 ≤ δ) (hu : δ ≤ 1) (hf : Bounded f) (x : Ω) :
    δ ≤ bill δ f x :=
  le_min hu ((le_mul_of_one_le_left hd one_le_two).trans (le_add_of_nonneg_right (hf.lower x)))

theorem bill_moment (hd : 0 ≤ δ)
    (hg : ∀ i, Bounded (g i)) (hm : Moment μ g ε) :
    Moment μ (fun i => bill δ (g i)) (2*δ + ε) := by
  intro S
  let c := 2*δ
  have hc : 0 ≤ c := mul_nonneg zero_le_two hd
  have h (i) : UnitTest (g i) := ⟨(hg i).measurable,(hg i).lower,(hg i).upper⟩
  let v (T : Finset I) (x : Ω) := c^T.card * (∏ i ∈ S \ T, g i) x
  have hi : ∀ T ∈ S.powerset, Integrable (v T) μ := fun T _ =>
    (UnitTest.prod h (S \ T)).integrable.const_mul _
  have hh (i) : UnitTest (bill δ (g i)) :=
    let u := bounded_bill hd (hg i)
    ⟨u.measurable,u.lower,u.upper⟩
  calc
    _ ≤ ∫ x, ∑ T ∈ S.powerset, v T x ∂μ := by
      refine integral_mono (UnitTest.prod hh S).integrable (integrable_finsetSum _ hi) ?_
      intro x
      change (∏ i ∈ S, bill δ (g i)) x ≤ ∑ T ∈ S.powerset, v T x
      rw [Finset.prod_apply]
      simp only [v, Finset.prod_apply]
      refine le_trans (b := ∏ i ∈ S, (c + g i x))
        (prod_le_prod₀ (fun i _ => (hh i).nonneg x) (fun i _ => min_le_right _ _)) ?_
      rw [prod_add]
      simp only [prod_const,le_refl]
    _ = ∑ T ∈ S.powerset, ∫ x, v T x ∂μ := integral_finsetSum S.powerset hi
    _ ≤ ∑ T ∈ S.powerset, c^T.card * ε^(S \ T).card := by
      refine sum_le_sum fun T _ => ?_
      rw [show v T = (fun x => c^T.card * (∏ i ∈ S \ T, g i) x) from rfl,integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hm _) (pow_nonneg hc _)
    _ = (c+ε)^S.card := by
      simpa only [prod_const] using (prod_add (fun _ => c) (fun _ => ε) S).symm

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Gate
end
