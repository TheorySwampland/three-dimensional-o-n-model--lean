module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Match.Noise.Definition

/-! Transfer the analytic posterior along the filling and the coordinate bijection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Match.Noise

open MeasureTheory ProbabilityTheory StatisticalMechanics.FixedCenter.Five
open scoped ENNReal

private theorem pdf_coordinates {K J : Type} [Fintype K] [Fintype J] (e : K ≃ J)
    (x : J → ℝ) (y : K → ℝ) :
    Heat.pdf 1 (x ∘ e) y = Heat.pdf 1 x (coordinates e y) := by
  unfold Heat.pdf
  rw [← e.prod_comp]
  exact Finset.prod_congr rfl fun i _ => by rw [coordinates_apply]; rfl

theorem post_coordinates {K J Ω : Type} [Fintype K] [Fintype J] [MeasurableSpace Ω]
    (e : K ≃ J) (μ : Measure Ω) (W : Ω → J → ℝ) (y : K → ℝ) :
    Heat.post μ (fun ω => W ω ∘ e) 1 y = Heat.post μ W 1 (coordinates e y) := by
  simp only [Heat.post,Heat.density,pdf_coordinates e]

theorem post_map {K Ω Z : Type} [Fintype K] [MeasurableSpace Ω] [MeasurableSpace Z]
    (μ : Measure Ω) {f : Ω → Z} (hf : Measurable f) {W : Z → K → ℝ}
    (hW : Measurable W) (y : K → ℝ) :
    (Heat.post μ (W ∘ f) 1 y).map f = Heat.post (μ.map f) W 1 y := by
  have hd : Heat.density (μ.map f) W 1 y = Heat.density μ (W ∘ f) 1 y := by
    unfold Heat.density
    rw [integral_map hf.aemeasurable (Heat.measurable_pdf_left hW 1 y).aestronglyMeasurable]
    rfl
  have hp : Measurable (fun z => ENNReal.ofReal
      (Heat.pdf 1 (W z) y/Heat.density μ (W ∘ f) 1 y)) :=
    ((Heat.measurable_pdf_left hW 1 y).div_const _).ennreal_ofReal
  ext s hs
  rw [Measure.map_apply hf hs,Heat.post,Heat.post,hd,
    withDensity_apply _ (hf hs),withDensity_apply _ hs,setLIntegral_map hs hp hf]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Match.Noise
