module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Prediction.Response
public import ONModel3D.StatisticalMechanics.CenterPlane.Observed

/-! A detector can be replaced by two events, one on each side of the
clipping interval. Both events are measured in the free cube and use
the original thermal bond. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Prediction

open Filter MeasureTheory
open StatisticalMechanics.CenterPlane (observed)
open Stress.Fixed (prediction predictionWall gibbsAverage IsBoundedObservable integral_wall_mul_gibbsAverage)
open Stress.Fixed.Construction (freeCube prediction_wall wall_dependsOn)

variable {r : ℕ} {F : Probe} {D ε δ M : ℝ}

/-- A rare event test at the lattice radius r. -/
def Event (r : ℕ) (F : Probe) (ε δ : ℝ) : Prop :=
  ∀ E, MeasurableSet[observed 2 (predictionWall r)] E → (freeCube r).toMeasure.real E ≤ δ →
    |∫ σ in E, F σ ∂(freeCube r).toMeasure| ≤ ε

private theorem event_mean (hr : 0 < r) (hf : IsBoundedObservable F)
    {E : Set (SpinConfiguration 2)} (he : MeasurableSet[observed 2 (predictionWall r)] E) :
    (∫ σ in E, gibbsAverage (box (r-1)) F σ ∂(freeCube r).toMeasure) =
      ∫ σ in E, F σ ∂(freeCube r).toMeasure := by
  classical
  let H := E.indicator (fun _ => (1 : ℝ))
  have hH : IsBoundedObservable H := by
    refine ⟨measurable_const.indicator he.1, 1, fun σ => ?_⟩
    by_cases h : σ ∈ E <;> simp [H,h]
  have hd : DependsOn H (predictionWall r) := by
    intro σ τ hστ
    simp only [H, Set.indicator]
    exact if_congr (he.2 σ τ hστ) rfl rfl
  have h := integral_wall_mul_gibbsAverage hr hH hd hf
  have hi (G : Probe) : E.indicator G = fun σ => H σ * G σ := by
    funext σ
    by_cases hσ : σ ∈ E <;> simp [H,hσ]
  rw [← integral_indicator he.1, ← integral_indicator he.1, hi, hi]
  exact h

private theorem event_le {Z : Probe} (hz : IsBoundedObservable Z)
    (hm : (∫ σ, |Z σ| ∂(freeCube r).toMeasure) ≤ M) (hD : 0 < D)
    {E : Set (SpinConfiguration 2)} (he : MeasurableSet E) (h : ∀ σ ∈ E, D ≤ |Z σ|) :
    (freeCube r).toMeasure.real E ≤ M / D := by
  rw [le_div_iff₀ hD, ← smul_eq_mul, ← integral_indicator_const D he]
  refine (integral_mono ((integrable_const _).indicator he)
    (hz.integrable (freeCube r)).abs ?_).trans hm
  intro σ
  by_cases hs : σ ∈ E
  · rw [Set.indicator_of_mem hs]
    exact h σ hs
  · rw [Set.indicator_of_notMem hs]
    exact abs_nonneg _

theorem Event.excess_le (h : Event r F ε δ) (hr : 0 < r) (hf : IsBoundedObservable F)
    (hs : DependsOn F (box r : Set Site)) (hm : prediction F r ≤ M)
    (hD : 0 < D) (hδ : M / D ≤ δ) : excess F r D ≤ ε + ε := by
  let Z := gibbsAverage (box (r-1)) F
  have hz : IsBoundedObservable Z := hf.gibbsAverage _
  have hd : DependsOn Z (predictionWall r) := wall_dependsOn hr hf.1 hs
  let P := {σ | D < Z σ}
  let N := {σ | Z σ < -D}
  have hp : MeasurableSet[observed 2 (predictionWall r)] P :=
    ⟨measurableSet_lt measurable_const hz.1, fun _ _ he => by simp only [P,Set.mem_ofPred,hd he]⟩
  have hn : MeasurableSet[observed 2 (predictionWall r)] N :=
    ⟨measurableSet_lt hz.1 measurable_const, fun _ _ he => by simp only [N,Set.mem_ofPred,hd he]⟩
  rw [prediction_wall hf.1] at hm
  have h₁ := h P hp ((event_le hz hm hD hp.1 fun σ hσ =>
    (le_of_lt (show D < Z σ from hσ)).trans (le_abs_self _)).trans hδ)
  have h₂ := h N hn ((event_le hz hm hD hn.1 fun σ hσ =>
    (show D ≤ -Z σ by linarith only [show Z σ < -D from hσ]).trans (neg_le_abs _)).trans hδ)
  rw [← event_mean hr hf hp] at h₁
  rw [← event_mean hr hf hn] at h₂
  refine le_trans ?_ (add_le_add ((le_abs_self _).trans h₁) ((neg_le_abs _).trans h₂))
  rw [← sub_eq_add_neg, ← integral_indicator hp.1, ← integral_indicator hn.1, excess]
  have hi := hz.integrable (freeCube r)
  rw [← integral_sub (hi.indicator hp.1) (hi.indicator hn.1)]
  refine integral_mono ((integrable_const (0 : ℝ)).sup
    (hi.abs.sub (integrable_const D))) ((hi.indicator hp.1).sub (hi.indicator hn.1)) ?_
  intro σ
  change max 0 (|Z σ| - D) ≤ P.indicator Z σ - N.indicator Z σ
  simp only [P,N,Set.indicator,Set.mem_ofPred]
  split_ifs <;> rw [abs_eq_max_neg] <;> grind

/-- A dimensionless small-event criterion at one lattice scale. -/
def SmallEvents (ν : ProbabilityMeasure (SpinConfiguration 2)) : Prop :=
  ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ᶠ r : ℕ in atTop, ∀ E,
    MeasurableSet[observed 2 (predictionWall r)] E → (freeCube r).toMeasure.real E ≤ δ →
    |∫ σ in E, Unit.U ν 0 σ ∂(freeCube r).toMeasure| ≤ ε * Unit.p ν r

theorem SmallEvents.normalized_event {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (h : SmallEvents ν) (hν : IsFreeBoundaryState NonGaussian.betaChi ν) (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ᶠ r : ℕ in atTop, Event r (normalized ν r) ε δ := by
  obtain ⟨δ,hδ,he⟩ := h ε hε
  refine ⟨δ,hδ,?_⟩
  filter_upwards [he] with r hr
  intro E hm hsmall
  have hp := Unit.p_pos hν r
  unfold normalized
  rw [integral_div, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  exact hr E hm hsmall

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Prediction
