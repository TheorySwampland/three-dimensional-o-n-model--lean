module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Field
import Mathlib.Tactic.Positivity

/-! Uniformity in the argument of a moving Taylor polynomial.
The product filter yields one radius and one threshold for all points. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path

open Filter Asymptotics Meet
open scoped Topology ENNReal

variable {ι α E T F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {l : Filter ι} {l' : Filter α} {σ : α → ι} {w : ι → ℝ} {k : ℕ}
    {Y : ι → FormalMultilinearSeries ℝ E T}
    {g : ι → FormalMultilinearSeries ℝ E E}

theorem bounded_reindex (hY : BoundedCoeff l Y) (hσ : Tendsto σ l' l) :
    BoundedCoeff l' (Y ∘ σ) :=
  fun n => (hY n).comp_tendsto hσ

theorem multiple_reindex (hm : Multiple l w Y g) (hσ : Tendsto σ l' l) :
    Multiple l' (w ∘ σ) (Y ∘ σ) (g ∘ σ) := by
  obtain ⟨A, hA, ha⟩ := hm
  refine ⟨A ∘ σ, bounded_reindex hA hσ, fun n N => ?_⟩
  obtain ⟨C, hC, hh⟩ := ha n N
  exact ⟨C, hC, hσ.eventually hh⟩

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
private theorem local_bound {H : ι → E → F} {A : ι → E → ℝ}
    (ha : ∀ i z, 0 ≤ A i z)
    (he : (fun p : ι × E => H p.1 p.2) =O[l ×ˢ 𝓝 (0 : E)] fun p => A p.1 p.2) :
    ∃ C > (0 : ℝ), ∃ r > (0 : ℝ), ∀ᶠ i in l, ∀ z : E, ‖z‖ < r → ‖H i z‖ ≤ C * A i z := by
  obtain ⟨C, hC, hbound⟩ := he.exists_pos
  obtain ⟨a, hu, b, hb, hstep⟩ := eventually_prod_iff.mp hbound.bound
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hb
  refine ⟨C, hC, r, hr, ?_⟩
  filter_upwards [hu] with i hi z hz
  have he' : ‖H i z‖ ≤ C * ‖A i z‖ := hstep hi (hball z (by rwa [Metric.mem_ball, dist_zero_right]))
  rwa [Real.norm_of_nonneg (ha i z)] at he'

/-- The differential defect for an actual polynomial has a uniform
quadratic speed allowance, even when the drift is smaller than every
power of the displacement. -/
theorem uniform_defect [CompleteSpace F] {W : T → E →L[ℝ] F}
    {p : FormalMultilinearSeries ℝ T (E →L[ℝ] F)} {a : T} {R : ℝ≥0∞}
    {q : ι → FormalMultilinearSeries ℝ E F}
    (h : HasFPowerSeriesOnBall W p a R) (hY : BoundedCoeff l Y)
    (hu : Tendsto (fun i => origin (Y i)) l (𝓝 a))
    (hm : Multiple l w (fun i => (q i).derivSeries - substitute p a (Y i)) g)
    (hg : BoundedCoeff l g) (hw : Tendsto w l (𝓝 0))
    (hz : Tendsto (fun i => (g i).partialSum (k+2) 0) l (𝓝 0)) :
    ∃ C > (0 : ℝ), ∃ r > (0 : ℝ), ∀ᶠ i in l, ∀ z : E, ‖z‖ < r →
      ‖fderiv ℝ ((q i).partialSum (k+2)) z - W ((Y i).partialSum (k+2) z)‖ ≤
        C * (‖(g i).partialSum (k+2) z‖ + ‖z‖ ^ (k+1) + w i ^ 2) := by
  have hσ : Tendsto Prod.fst (l ×ˢ 𝓝 (0 : E)) l := tendsto_fst
  have hm' : Multiple (l ×ˢ 𝓝 (0 : E)) (w ∘ Prod.fst)
      (fun i => ((q ∘ Prod.fst) i).derivSeries - substitute p a ((Y ∘ Prod.fst) i))
      (g ∘ Prod.fst) := by
    simpa only [Function.comp_def] using multiple_reindex hm hσ
  have he := analytic_defect (l := l ×ˢ 𝓝 (0 : E)) (y := Prod.snd)
    (Y := Y ∘ Prod.fst) (g := g ∘ Prod.fst) (q := q ∘ Prod.fst) (w := w ∘ Prod.fst)
    (k := k) h (bounded_reindex hY hσ)
    (hu.comp hσ) hm' (bounded_reindex hg hσ)
    tendsto_snd (hw.comp hσ) (hz.comp hσ)
  exact local_bound
    (H := fun i z => fderiv ℝ ((q i).partialSum (k+2)) z - W ((Y i).partialSum (k+2) z))
    (A := fun i z => ‖(g i).partialSum (k+2) z‖ + ‖z‖ ^ (k+1) + w i ^ 2)
    (fun _ _ => by positivity) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path
