module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Positive.Covariance

/-! Change from physical units of a heated law to units of its two-point
function at a variable radius. The two endpoints of the covariance are
transported by the same map of the entire vector field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared

open Critical Collision Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

/-- Change the length unit in a vector-valued smearing. -/
def spatial (r : ℝ) : SpinTest 2 →L[ℝ] SpinTest 2 :=
  if hr : 0 < r then (r ^ 3)⁻¹ • Dilation.pull ⟨r⁻¹, inv_pos.mpr hr⟩ else 0

/-- At radius `r`, each magnetic leg is divided by the square root of
the measured two-point function. -/
def zoom (P : FieldLaw 2) (G : ℝ → ℝ) (r : ℝ) : FieldLaw 2 :=
  (P.map (fun ω => ω.comp (spatial r))).map (fun ω => (Real.sqrt (G r))⁻¹ • ω)

variable {r t u : ℝ} {G : ℝ → ℝ}

theorem spatial_component (hr : 0 < r) (i : Fin (2 : ℕ+)) (f : RealTest) :
    spatial r (componentTest i f) = componentTest i (resize f r) := by
  apply SchwartzMap.ext
  intro x
  rw [spatial, dite_eq_left hr, componentTest_apply, resize_apply f hr, mul_smul]
  rfl

theorem resize_resize (f : RealTest) (ht : 0 < t) (hr : 0 < r) :
    resize (resize f t) r = resize f (t*r) := by
  apply SchwartzMap.ext
  intro x
  rw [resize_apply _ hr, resize_apply _ ht, resize_apply _ (mul_pos ht hr), smul_smul,
    mul_pow, mul_inv, mul_inv, ← mul_assoc, mul_comm ((r ^ 3)⁻¹)]

theorem moment_spatial (P : FieldLaw 2) (hr : 0 < r) (f g : List RealTest) :
    moment (P.map (fun ω => ω.comp (spatial r))) f g =
      moment P (f.map (fun p => resize p r)) (g.map (fun p => resize p r)) := by
  have hc : Continuous (fun ω : Field 2 => ω.comp (spatial r)) :=
    ((spatial r).precomp ℝ).continuous
  rw [moment, ProbabilityMeasure.toMeasure_map, integral_map hc.measurable.aemeasurable
    (continuous_word f g).aestronglyMeasurable]
  have he (ω : Field 2) :
      magnetic (ω.comp (spatial r)) = magnetic ω ∘ (fun p => resize p r) := by
    funext f
    simp only [magnetic, ContinuousLinearMap.comp_apply, spatial_component hr, Function.comp_apply]
  simp only [moment, he, List.map_map]

theorem dipoleCov_spatial (P : FieldLaw 2) (H A : Dipole)
    (hr : 0 < r) (ht : 0 < t) (hu : 0 < u) :
    dipoleCov (P.map (fun ω => ω.comp (spatial r))) (H.scale t) (A.scale u) =
      dipoleCov P (H.scale (t*r)) (A.scale (u*r)) := by
  simp only [dipoleCov, Dipole.scale, moment_spatial P hr, List.map_cons, List.map_nil,
    resize_resize _ ht hr, resize_resize _ hu hr]

/-- Both changes of normalization cancel exactly, with no power-law
assumption on the two-point function of the original heated law. -/
theorem covariance_zoom (P : FieldLaw 2) (H A : Dipole)
    (hr : 0 < r) (hG : 0 < G r) (ht : 0 < t) (hu : 0 < u) :
    covariance (zoom P G r) (fun s => G (s*r) / G r) H A t u =
      covariance P G H A (t*r) (u*r) := by
  have he : (fun s => G (s*r) / G r) = fun s => (Real.sqrt (G r))⁻¹ ^ 2 * G (s*r) := by
    funext s
    rw [inv_pow, Real.sq_sqrt hG.le, div_eq_mul_inv, mul_comm]
  rw [zoom, he, covariance_map_smul _
    (inv_ne_zero (Real.sqrt_pos.mpr hG).ne') (fun s => G (s*r))]
  simp only [covariance, dipoleCov_spatial P _ _ hr ht hu]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared
