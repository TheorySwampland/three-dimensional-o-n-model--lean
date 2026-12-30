module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Display
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two alarms have the same unconditional mean.
This turns a comparison of conditional samples into the full
sum of absolute differences between prediction rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier

open Finset MeasureTheory
open scoped Classical

variable {Ω X Y Z A T : Type} [MeasurableSpace Ω] [Fintype X]
    {r : Ω → X} {μ : Measure Ω} {p : X → ℝ} {f : X → Y}
    {a : X → A} {g : Y → Z} {J : T → Ω → ℝ} {P : Finset (Finset T)}
    {δ q : ℝ}

variable [IsProbabilityMeasure μ]

theorem Display.normal (h : Display μ r p) : ∑ x, p x = 1 := by
  simpa using (h.law (fun _ => 1)).symm

theorem Display.average (h : Display μ r p) (f : X → Y) {u : Ω → ℝ}
    (hu : Bounded u) :
    (∑ x, p x * ∫ ω, u ω ∂slice μ r f (f x)) ≤ ∫ ω, u ω ∂μ := by
  rw [← Trace.mass_sum univ p f (fun y => ∫ ω, u ω ∂slice μ r f y)]
  calc
    _ ≤ ∑ y ∈ univ.image f, ∫ ω, (cell r f y).indicator u ω ∂μ := by
      refine sum_le_sum fun y _ => ?_
      rw [integral_indicator (h.known_cell f y),h.slice_mean,← mul_assoc]
      by_cases hy : Trace.mass univ p f y = 0
      · rw [hy,zero_mul,zero_mul]
        exact integral_nonneg hu.lower
      rw [mul_inv_cancel₀ hy,one_mul]
    _ = _ := by
      rw [← integral_finsetSum _ (fun y _ => (hu.integrable μ).indicator (h.known_cell f y))]
      refine integral_congr_ae (.of_forall fun ω => ?_)
      change (∑ i ∈ univ.image f, (cell r f i).indicator u ω) = u ω
      rw [sum_eq_single_of_mem _ (mem_image_of_mem f (mem_univ (r ω)))]
      · exact Set.indicator_of_mem (show ω ∈ cell r f (f (r ω)) from rfl) _
      intro y _ hy
      exact Set.indicator_of_notMem (show ω ∉ cell r f y from Ne.symm hy) _

variable [Fintype A]

private theorem difference {u v : A → ℝ} {E : ℝ} (hn : ∑ b, u b = ∑ b, v b)
    (hc : ∀ t : A → ℝ, (∀ b, t b ∈ Set.Icc (0:ℝ) 1) →
      ∑ b, u b * t b ≤ (∑ b, v b * t b) + E) :
    ∑ b, |u b - v b| ≤ 2*E := by
  let t := fun b => if v b ≤ u b then (1:ℝ) else 0
  have ht : ∀ b, t b ∈ Set.Icc (0:ℝ) 1 := by
    intro b
    unfold t
    split <;> simp
  have he (b) : |u b - v b| = 2*(u b*t b - v b*t b) - (u b-v b) := by
    by_cases hb : v b ≤ u b
    · rw [abs_of_nonneg (sub_nonneg.mpr hb)]
      simp only [t,ite_eq_left hb]
      ring
    rw [abs_of_neg (sub_neg.mpr (not_le.mp hb))]
    simp only [t,ite_eq_right hb]
    ring
  simp only [he,sum_sub_distrib,← mul_sum]
  linarith only [hn,hc t ht]

omit [IsProbabilityMeasure μ] in
theorem Display.rows (h : Display μ r p) {x : X} (hx : 0 < p x) {E : ℝ}
    (hc : Compare (slice μ r f (f x)) (slice μ r (g ∘ f) (g (f x))) (a ∘ r) E) :
    ∑ b, |Trace.conditional univ p f a (f x) b -
      Trace.conditional univ p (g ∘ f) a (g (f x)) b| ≤ 2*E := by
  have ht {U : Type} (l : X → U) :
      ∑ b, Trace.conditional univ p l a (l x) b = 1 := by
    simpa using (h.row l (l x) a (fun _ => 1)).symm.trans (h.slice_one l hx)
  refine difference ((ht f).trans (ht (g ∘ f)).symm) ?_
  intro t hu
  have hb : Bounded (fun ω => t (a (r ω))) :=
    ⟨h.measurable (t ∘ a),fun _ => (hu _).1,fun _ => (hu _).2⟩
  rw [← h.row,← h.row]
  exact hc _ hb fun _ _ h' => congrArg t h'

theorem Display.cost (h : Display μ r p) (hj : ∀ i, Bounded (J i))
    (hc : ∀ x, 0 < p x →
      Cross (slice μ r f (f x)) (slice μ r (g ∘ f) (g (f x))) (a ∘ r) δ P J) :
    Trace.cost univ p f a g ≤ 2*δ + 4*(∫ ω, alarm P J ω ∂μ) := by
  let price {U : Type} (l : X → U) (x : X) := ∫ ω, alarm P J ω ∂slice μ r l (l x)
  have he {U : Type} (l : X → U) :
      ∑ x, p x * price l x ≤ ∫ ω, alarm P J ω ∂μ :=
    h.average l (bounded_alarm hj _)
  calc
    _ ≤ ∑ x, p x * (2*(δ + price f x + price (g ∘ f) x)) := by
      apply sum_le_sum
      intro x _
      rcases (h.nonneg x).eq_or_lt with hx|hx
      · rw [← hx,zero_mul,zero_mul]
      exact mul_le_mul_of_nonneg_left (h.rows hx (hc x hx)) hx.le
    _ = 2 * ((∑ x, p x)*δ + (∑ x, p x*price f x) + ∑ x, p x*price (g ∘ f) x) := by
      rw [sum_mul,← sum_add_distrib,← sum_add_distrib,mul_sum]
      exact sum_congr rfl fun x _ => by ring
    _ ≤ _ := by
      rw [h.normal]
      linarith only [he f,he (g ∘ f)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier
end
