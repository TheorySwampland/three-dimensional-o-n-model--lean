module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Tangent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.CoordinatesFlux
public import Mathlib.MeasureTheory.Function.Jacobian

/-! Return the scalar cutoff to physical space. Its vertical
work against the actual field is the transported stress flux.
The cubic conversion is explicit because one stress in the table
is measured in units of the reference aperture. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel

open Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open scoped Topology ContDiff
open Delete.Exterior.Shell (base cutoff cutoff_smooth)
open Delete.Exterior.Packing renaming sites → insertionSites

variable {o : Point 2} {r t : ℝ} {s : Marks}

def wind (o : Point 2) (r t : ℝ) (s : Marks) (x : Point 2) : ℝ :=
  1 - cutoff (insertionSites s) (returnTo o r t x)

def reaction (G : Fin 3 → Point 2 → ℝ) (f : Point 2 → ℝ) (x : Point 2) :=
  ∑ j, fderiv ℝ f x (axis j) * G j x

def work (G : Fin 3 → Point 2 → ℝ) (f : Point 2 → ℝ) :=
  ∫ x, reaction G f x

theorem Deformation.wind_smooth (h : Deformation r t) (o : Point 2) (s : Marks) :
    ContDiff ℝ ∞ (wind o r t s) :=
  contDiff_const.sub ((cutoff_smooth _).comp (h.smooth_return o))

theorem Deformation.wind_travel (h : Deformation r t) (o : Point 2) (s : Marks) :
    wind o r t s ∘ travel o r t = fun y => 1 - cutoff (insertionSites s) y := by
  funext y
  rw [Function.comp_apply,wind,h.left]

theorem Deformation.wind_pull (h : Deformation r t) (o : Point 2) (s : Marks)
    (y w : Point 2) :
    fderiv ℝ (wind o r t s) (travel o r t y) (fderiv ℝ (travel o r t) y w) =
      -fderiv ℝ (cutoff (insertionSites s)) y w := by
  have he := fderiv_comp y (((h.wind_smooth o s).differentiable (by simp)) _)
    ((travel_smooth o r t).differentiable (by simp) y)
  have hc := ((((cutoff_smooth (insertionSites s)).differentiable
    (by simp)) y).hasFDerivAt.const_sub 1).fderiv
  rw [h.wind_travel,hc] at he
  exact DFunLike.congr_fun he.symm w

theorem Deformation.wind_component (h : Deformation r t) (o : Point 2) (s : Marks)
    (y : Point 2) (j : Fin 3) :
    component r⁻¹ (insertionSites s) y j =
      fderiv ℝ (wind o r t s) (travel o r t y) (axis j) +
        t * component r⁻¹ ∅ y j * fderiv ℝ (wind o r t s) (travel o r t y) (axis 2) := by
  have hr := h.positive
  rw [component,component,← bare,neg_mul,← mul_neg,← h.wind_pull o s y (axis j),
    tangent,map_add,map_smul,map_smul]
  simp only [smul_eq_mul]
  field_simp

theorem Deformation.clock (h : Deformation r t) (o : Point 2) (s : Marks)
    (y : Point 2) (j : Fin 3) :
    transport (matrix r⁻¹) (test r⁻¹) s t y j =
      (1 + t*component r⁻¹ ∅ y 2) * fderiv ℝ (wind o r t s) (travel o r t y) (axis j) := by
  rw [formula,h.wind_component o s y j,h.wind_component o s y 2]
  ring

namespace Experiment

variable {ι : Type*} {Z : Experiment ι}

def traction (Z : Experiment ι) (U : Ultrafilter ι) (s : Marks) (t : ℝ)
    (j : Fin 3) (x : Point 2) :=
  Z.unit⁻¹^3 * Z.field U s t j x

theorem change (h : Deformation Z.unit t) (U : Ultrafilter ι) (hs : Within shell s) :
    Z.flux U s t = work (Z.traction U s t) (wind Z.origin Z.unit t s) := by
  let f := travel Z.origin Z.unit t
  have hf (x : Point 2) (_ : x ∈ Set.univ) :
      HasFDerivWithinAt f (fderiv ℝ f x) Set.univ x :=
    ((travel_smooth _ _ _).differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt
  have he := integral_image_eq_integral_abs_det_fderiv_smul volume
    MeasurableSet.univ hf (h.bijective Z.origin).1.injOn
      (reaction (Z.traction U s t) (wind Z.origin Z.unit t s))
  rw [Set.image_univ,Set.range_eq_univ.mpr (h.bijective Z.origin).2,
    setIntegral_univ,setIntegral_univ] at he
  rw [Z.flux_full U hs t,work,he]
  refine integral_congr_ae (.of_forall fun y => ?_)
  have hr := h.positive
  dsimp only [f]
  rw [abs_of_pos (h.det_pos _ _),h.jacobian,smul_eq_mul,reaction,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h.clock Z.origin,traction]
  field_simp

end Experiment
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel
end
