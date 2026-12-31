module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Prediction.Barrier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Changing the local reading at fixed resolution costs at most its
unconditional first moment. Then shorten the record using the shield. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed

open Filter Finset MeasureTheory
open Shield Shield.Frontier
open Stress.Fixed.Gap.Report (Test)
open scoped Classical

variable {Ω X A T Y : Type} [MeasurableSpace Ω] {μ ν : Measure Ω} {a : Ω → A}
    {g f : Ω → ℝ} {M E δ : ℝ}
variable [Fintype X] {r : Ω → X} {p : X → ℝ} {b : X → Y}
    {N : ℝ} {u : Ω → ℝ}

theorem average_le (h : Display μ r p) (b : X → Y)
    (hg : Integrable g μ) (hn : ∀ ω, 0 ≤ g ω) :
    ∑ x, p x * (∫ ω, g ω ∂slice μ r b (b x)) ≤ ∫ ω, g ω ∂μ := by
  rw [← Trace.mass_sum univ p b (fun y => ∫ ω, g ω ∂slice μ r b y)]
  calc
    _ ≤ ∑ y ∈ univ.image b, ∫ ω, (cell r b y).indicator g ω ∂μ := by
      refine sum_le_sum fun y _ => ?_
      rw [integral_indicator (h.known_cell b y),h.slice_mean,← mul_assoc]
      by_cases hy : Trace.mass univ p b y = 0
      · rw [hy,zero_mul,zero_mul]
        exact integral_nonneg hn
      rw [mul_inv_cancel₀ hy,one_mul]
    _ = _ := by
      rw [← integral_finsetSum _ (fun y _ => hg.indicator (h.known_cell b y))]
      refine integral_congr_ae (.of_forall fun ω => ?_)
      change (∑ i ∈ univ.image b, (cell r b i).indicator g ω) = g ω
      rw [sum_eq_single_of_mem _ (mem_image_of_mem b (mem_univ (r ω)))]
      · exact Set.indicator_of_mem (show ω ∈ cell r b (b (r ω)) from rfl) _
      intro y _ hy
      exact Set.indicator_of_notMem (show ω ∉ cell r b y from Ne.symm hy) _

variable [IsProbabilityMeasure μ]

theorem same_record (h : Display μ r p) (b : X → Y) (hf : Test f M) (hg : Test g N) :
    ∑ x, p x * |(∫ ω, g ω ∂slice μ r b (b x)) - (∫ ω, f ω ∂slice μ r b (b x))| ≤
      ∫ ω, |g ω - f ω| ∂μ := by
  refine le_trans ?_ (average_le (g := fun ω => |g ω - f ω|) h b
    ((hg.integrable μ).sub (hf.integrable μ)).abs (fun _ => abs_nonneg _))
  refine sum_le_sum fun x _ => ?_
  rcases (h.nonneg x).eq_or_lt with hx|hx
  · rw [← hx,zero_mul,zero_mul]
  have : IsProbabilityMeasure (slice μ r b (b x)) := prob h b hx
  apply mul_le_mul_of_nonneg_left _ hx.le
  rw [← integral_sub (hg.integrable _) (hf.integrable _)]
  exact abs_integral_le_integral_abs

theorem change_bound (h : Display μ r p) (hc : Barrier μ r p b u E)
    (hM : 0 < M) (hf : Test f M) (ha : Reads u f) (hg : Test g N) :
    ∑ x, p x * |(∫ ω, g ω ∂slice μ r id x) - (∫ ω, f ω ∂slice μ r b (b x))| ≤
      (∫ ω, |g ω - f ω| ∂μ) + 2*M*E := by
  refine le_trans ?_ (add_le_add (same_record h id hf hg) (hc f ha M hM hf))
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (h.nonneg x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed
end
