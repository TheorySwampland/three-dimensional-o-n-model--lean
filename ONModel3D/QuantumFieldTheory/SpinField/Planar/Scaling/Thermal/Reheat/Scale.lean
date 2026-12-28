module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Zoom
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Fluctuation

/-! A fixed physical zoom changes the mesh and the field multiplier.
It preserves the underlying spin law and the original thermal dose. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open scoped Topology

open Infrared (zoom spatial)
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {T : ℕ → ℝ} {q : ℝ} {u : ℕ → ℕ} {Q P : FieldLaw 2}

variable {G : ℝ → ℝ} {r s : ℝ}

/-- The lattice spacing observed at radius `s`. -/
def zoomMesh (s : ℝ) (hs : 0 < s) (a : Spacing) : Spacing :=
  Dilation.mesh ⟨s⁻¹, inv_pos.mpr hs⟩ a

/-- The original multiplier divided by the measured standard deviation. -/
def zoomUnit (w : Spacing) {g : ℝ} (hg : 0 < g) : Spacing :=
  ⟨(Real.sqrt g)⁻¹ * w.val, mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hg)) w.property⟩

theorem zoomMesh_vanishing {a : ℕ → Spacing} (ha : Vanishing a) (hs : 0 < s) :
    Vanishing (fun i => zoomMesh s hs (a i)) := by
  have ht := Tendsto.const_mul s⁻¹ (show Tendsto (fun i => (a i).val) atTop (𝓝 0) from ha)
  rw [mul_zero] at ht
  exact ht

theorem zoomUnit_sq (w : Spacing) {g : ℝ} (hg : 0 < g) :
    (zoomUnit w hg).val ^ 2 = w.val ^ 2 / g := by
  rw [zoomUnit, mul_pow, inv_pow, Real.sq_sqrt hg.le, div_eq_inv_mul]

theorem zoom_law (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hS : IsRawField S) (z : Spacing → Spacing) (a : Spacing) (hs : 0 < s) (hg : 0 < G s) :
    zoom (law ν S z a) G s = law ν S (fun _ => zoomUnit (z a) hg) (zoomMesh s hs a) := by
  have hc : Continuous (fun ω : Field 2 => ω.comp (spatial s)) := ((spatial s).precomp ℝ).continuous
  apply ProbabilityMeasure.toMeasure_injective
  simp only [zoom, law, ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (continuous_const_smul _).measurable hc.measurable,
    Measure.map_map ((continuous_const_smul _).comp hc).measurable ((lattice_scaled hS z) a).1]
  refine congrArg (fun f => ν.toMeasure.map f) ?_
  funext σ
  apply ContinuousLinearMap.ext
  intro f
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, zoomMesh, zoomUnit, spatial,
    dite_eq_left hs, smul_apply, smul_eq_mul, Dilation.raw hS, map_smul, inv_pow]
  ring

/-- A fixed linear change of vector tests transports the full family
of mixed moments and their integrability. -/
theorem precomp_limit {X : ℕ → FieldLaw 2} (hl : HasFieldLimit atTop X P)
    (L : SpinTest 2 →L[ℝ] SpinTest 2) :
    HasFieldLimit atTop (fun j => (X j).map (fun ω => ω.comp L))
      (P.map (fun ω => ω.comp L)) := by
  have hc : Continuous (fun ω : Field 2 => ω.comp L) := (L.precomp ℝ).continuous
  refine ⟨ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hl.1 hc, ?_⟩
  intro n f
  have hm := (OrderedPhase.continuous_product f).stronglyMeasurable
  have hi (Y : FieldLaw 2) :
      Integrable (fun ω => ∏ i, ω (f i)) (Y.map (fun ω => ω.comp L)).toMeasure ↔
      Integrable (fun ω => ∏ i, ω (L (f i))) Y.toMeasure := by
    rw [ProbabilityMeasure.toMeasure_map, integrable_map_measure hm.aestronglyMeasurable hc.measurable.aemeasurable]
    rfl
  have he (Y : FieldLaw 2) :
      mixedMoment (Y.map (fun ω => ω.comp L)) f = mixedMoment Y (L ∘ f) := by
    rw [mixedMoment, ProbabilityMeasure.toMeasure_map, integral_map hc.measurable.aemeasurable hm.aestronglyMeasurable]
    rfl
  obtain ⟨h₁, h₂, ht⟩ := hl.2 n (L ∘ f)
  refine ⟨(hi P).mpr h₁, fun j => (hi _).mpr (h₂ j), ?_⟩
  simpa only [he] using ht

theorem zoom_limit (hS : IsRawField S) (h : HeatedLimit ν S p T q u Q P)
    (hs : 0 < s) (hg : 0 < G s) :
    HasFieldLimit atTop (fun j => law (row T q (u j)) S
      (fun _ => zoomUnit (probeUnit ν S p (reciprocal (u j) (h.pos j))) hg)
      (zoomMesh s hs (reciprocal (u j) (h.pos j)))) (zoom P G s) := by
  have he (j : ℕ) := (zoom_law (row T q (u j)) hS (probeUnit ν S p)
    (reciprocal (u j) (h.pos j)) hs hg).symm
  simp_rw [he]
  exact fieldLimit_map_smul (precomp_limit h.heated (spatial s)) tendsto_const_nhds

/-- The two-point function at every fixed ratio in the new mesh. -/
theorem zoom_axis (h : HeatedLimit ν S p T q u Q P)
    (hl : AxisLimit ν S p T q u h.pos G) (hs : 0 < s) (hg : 0 < G s) (hr : 0 < r) :
    Tendsto (fun j =>
      (zoomUnit (probeUnit ν S p (reciprocal (u j) (h.pos j))) hg).val ^ 2 *
        axial (row T q (u j)) ⌊r * s * (u j : ℝ)⌋₊) atTop (𝓝 (G (r * s) / G s)) := by
  refine ((hl (r * s) (mul_pos hr hs)).div_const (G s)).congr fun j => ?_
  rw [value, zoomUnit_sq, div_mul_eq_mul_div]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
