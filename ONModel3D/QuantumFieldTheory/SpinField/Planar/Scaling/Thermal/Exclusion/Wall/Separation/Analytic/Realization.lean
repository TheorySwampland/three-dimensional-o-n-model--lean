module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Flux
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Response

/-! Assemble a local analytic continuation from an actual angular
table, its separated stress samples and lattice first differences.
No a priori pointwise limits or analyticity of the table are used. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic

open Filter MeasureTheory Module
open Delete.Exterior.Packing (History addOne geometry density_nonneg)
open Delete.Exterior.Packing renaming sites → insertionSites
open NonGaussian.Threshold (free_at_chi)
open Stress.Fixed.Gap.Report renaming Test → TestBound
open scoped Topology Classical

variable {E J ι : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [Fintype J]
    {μ : Measure E} [μ.IsAddHaarMeasure] {A : Set E} [IsFiniteMeasure (μ.restrict A)]
    {U : Ultrafilter ι} {c r M D x δ : ℝ} {N : ι → ℝ} {W : ι → Stress.Fixed.Observable}
    {V : E → Matrix3} {L : TensorRead E J}
    {f : ℝ → ι → ℝ} {F : Slots E J → ℝ → ι → ℝ}

theorem realize (ht : Current.BoundedTwist) (hd : finrank ℝ E = 3) (ha : MeasurableSet A)
    (hc : 0 < c) (hu : c ≤ 1) (hr : 0 < r) (hr' : r ≤ 1) (hm : 0 ≤ M)
    (hD : 0 ≤ D) (hδ : 0 ≤ δ) (hn : Tendsto N (U : Filter ι) atTop)
    (hw : ∀ i, TestBound (W i) 1) (hk : SmoothKernel A c δ V L)
    (hf : ∀ t ∈ Metric.ball (0:ℝ) r, f (x+t) =ᶠ[(U : Filter ι)] F [] t)
    (hs : ∀ s, History c s → Within A s → ∀ t ∈ Metric.ball (0:ℝ) r,
      ∀ᶠ i in (U : Filter ι), Sample (W i) s M D (F s t i))
    (hy : ∀ s, History c s → Within A s → ∀ t ∈ Metric.ball (0:ℝ) r,
      ∀ j, ∀ y ∈ A, y ∉ insertionSites s →
        ContinuousAt (fun z => limUnder (U : Filter ι) (F ((z,j)::s) t)) y)
    (he : ∀ s, History c s → Within A s → ∀ t ∈ Metric.ball (0:ℝ) r,
      Walk.Response (U : Filter ι) N (F s) t
        (∫ y, addOne (table U A F) s t (transport V L s t) y ∂μ.restrict A)) :
    Around E J (U : Filter ι) f x := by
  obtain ⟨C,hC,hb⟩ := exterior_bound free_at_chi ht
  obtain ⟨B,k,hg⟩ := geometry hd (Measure.restrict_le_self (μ := μ) (s := A)) hc hu
  have hq (s) (h : History c s) (hi : Within A s) (t) (h' : t ∈ Metric.ball (0:ℝ) r) :=
    sample_limit (hs s h hi t h') hw hb hC hD
  have hp (s) (h : History c s) (hi : Within A s) (t) (h' : t ∈ Metric.ball (0:ℝ) r) :
      Tendsto (F s t) (U : Filter ι) (𝓝 (table U A F s t)) := by
    rw [table,ite_eq_left hi]
    exact (hq s h hi t h').1
  refine ⟨μ.restrict A,c,B,C*M,3*δ,(C*D)^2,r,k,matrixCoefficients V L,table U A F,
    hg,hr,hr',by positivity,by positivity,by positivity,?_,?_⟩
  · refine Ward.of_matrix hg (by positivity) hδ (by positivity)
      (fun _ h => hk.active ha h) ?_ ?_ ?_
    · intro s h t ht'
      by_cases hi : Within A s
      · rw [table,ite_eq_left hi]
        exact (hq s h hi t ht').2
      rw [table,ite_eq_right hi,norm_zero]
      exact mul_nonneg (density_nonneg (by positivity) _) (sq_nonneg _)
    · exact fun s h d t ht' => hk.measured ha hc h (fun hi => hy s h hi t ht') d
    intro s h t ht'
    by_cases hi : Within A s
    · refine (he s h hi t ht').derivative hn ?_
      exact (Metric.isOpen_ball.eventually_mem ht').mono (fun u hu' => hp s h hi u hu')
    have h₁ : table U A F s = fun _ => (0:ℝ) := by
      funext u
      exact ite_eq_right hi
    have h₂ : addOne (table U A F) s t (transport V L s t) = fun _ => (0:ℝ) := by
      funext y
      simp [addOne,table_outside hi]
    rw [h₁,h₂,integral_zero]
    exact hasDerivAt_const _ _
  intro t ht'
  have h₀ : Within A ([] : Slots E J) := by simp [Within,insertionSites]
  exact (hp [] (by trivial) h₀ t ht').congr' (hf t ht').symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic
