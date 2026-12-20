module

public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Buffered
import all ONModel3D.StatisticalMechanics.LayerBridge.Surface.Double

/-! Extend a uniform estimate on a fixed small square to a large face
with a buffer at every site, os/vector/surface.md, lines 3–10 and 42–52. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface

open Filter LayerChain MeasureTheory

variable {N : ℕ+} {β : ℝ}

theorem smooth_region (k : Fin 3) (b w : ℕ)
    {F : ProbabilityMeasure (SpinConfiguration N) → ProbabilityMeasure (SpinConfiguration N) → ℝ}
    (hf : Continuous (Function.uncurry F)) (z : ℝ) {ε : ℝ} (he : 0 < ε)
    (h : ∀ μ ν, InRegion β (box w) μ → InRegion β (box w) ν →
      |(∑ y ∈ face k b, F (translate y μ) (translate y ν)) / ((face k b).card : ℝ) - z| ≤ ε/2) :
    ∀ᶠ L in atTop, ∀ μ ν, Buffered k L w β μ → Buffered k L w β ν →
      |(∑ x ∈ face k L, F (translate x μ) (translate x ν)) / ((face k L).card : ℝ) - z| ≤ ε := by
  let H : C(ProbabilityMeasure (SpinConfiguration N) × ProbabilityMeasure (SpinConfiguration N),ℝ) :=
    ⟨_, hf⟩
  filter_upwards [eventually_double k b ‖H‖ (half_pos he)] with L hL μ ν hμ hν
  let f (x : Site) := F (translate x μ) (translate x ν)
  have hb (x : Site) : |f x| ≤ ‖H‖ := by
    rw [← Real.norm_eq_abs]
    exact H.norm_coe_le_norm (translate x μ, translate x ν)
  refine (abs_sub_le _ _ _).trans ((add_le_add (hL f hb) ?_).trans_eq (add_halves ε))
  rw [abs_sub_comm]
  refine abs_sub_average_le (area_pos k L) ?_
  intro x hx
  rw [abs_sub_comm]
  simpa only [f, translate_add] using h _ _ (hμ x hx) (hν x hx)

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface
