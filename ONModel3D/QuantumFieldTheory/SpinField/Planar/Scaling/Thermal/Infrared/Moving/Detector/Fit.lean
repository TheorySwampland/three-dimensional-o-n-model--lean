module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Detector.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Removal.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Scale
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mode.Moment
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The two Cartesian samples give the original dipole test, with
its exact row normalization at the enlarged radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Detector

open Filter
open scoped Topology InnerProductSpace

open Critical Critical.Interaction MeasureTheory QFTInfra.Foundation
open Collision
open Stress.Multiple.Expansion.Window (placeTest placeTest_apply)
open Reheat (zoomMesh zoomUnit)

variable {S : LatticeFamily} {G : ℝ → ℝ} {s : ℝ}

theorem zoomed (hS : IsRawField S) (a z : Spacing) (hs : 0 < s) (hg : 0 < G s)
    (σ : SpinConfiguration 2) :
    (zoomUnit z hg).val • S (zoomMesh _ hs a) σ =
      (Real.sqrt (G s))⁻¹ • (z.val • S a σ).comp (spatial s) := by
  apply ContinuousLinearMap.ext
  intro f
  simp only [ContinuousLinearMap.comp_apply,zoomMesh,zoomUnit,spatial,dite_eq_left hs,
    smul_apply,smul_eq_mul,Dilation.raw hS,map_smul,inv_pow]
  ring

theorem place (Δ : ℝ) (t : Spacing) (f : RealTest) :
    placeTest Δ t 0 f = t.val ^ Δ • resize f t.val := by
  apply SchwartzMap.ext
  intro y
  rw [placeTest_apply,sub_zero,smul_apply,smul_eq_mul,resize_apply _ t.property,
    Real.rpow_sub t.property,show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,Real.rpow_natCast,
    div_eq_mul_inv,mul_assoc]
  rfl

theorem color (ω : Field 2) (Δ : ℝ) (t : Spacing) (l : Fin 2) :
    (word ((pair l).place Δ t 0)).apply (Real.sqrt 2 • ω) =
      2 * t.val ^ (2*Δ) * (ω (componentTest l (resize Correlation.outer.1 t.val)) *
        ω (componentTest l (resize Correlation.outer.2 t.val))) := by
  change (∏ i : Fin 2, Real.sqrt 2 * ω (componentTest (![l,l] i)
    (placeTest Δ t 0 ((pair l).f i)))) = _
  rw [Fin.prod_univ_two,place,place]
  change Real.sqrt 2 * ω (componentTest l (t.val ^ Δ • resize Correlation.outer.1 t.val)) *
    (Real.sqrt 2 * ω (componentTest l (t.val ^ Δ • resize Correlation.outer.2 t.val))) = _
  rw [show 2*Δ = Δ+Δ by ring,Real.rpow_add t.property]
  simp only [componentTest,map_smul,smul_eq_mul]
  rw [mul_mul_mul_comm (Real.sqrt 2),← sq, Real.sq_sqrt zero_le_two]
  ring

def factor (Δ : ℝ) (t : Spacing) (G : ℝ → ℝ) (s : ℝ) : ℝ :=
  t.val ^ (2*Δ) * (G (t.val * s) / G s)

theorem test (hS : IsRawField S) (z : UnitFn) (a : Spacing)
    (Δ : ℝ) (t : Spacing) (hs : 0 < s) (hg : 0 < G s) (ht : 0 < G (t.val * s)) :
    (1/2 : ℝ) •
      (sample hS (zoomMesh _ hs a) (zoomUnit (z a) hg) (word ((pair 0).place Δ t 0)) +
       sample hS (zoomMesh _ hs a) (zoomUnit (z a) hg) (word ((pair 1).place Δ t 0))) =
      factor Δ t G s • Infrared.outer hS z a G Correlation.outer (t.val * s) := by
  ext σ
  let ω := (z a).val • S a σ
  let η := (Real.sqrt (G s))⁻¹ • ω.comp (spatial s)
  have he : (Correlation.outer.scale t.val).read η =
      (G s)⁻¹ * (Correlation.outer.scale (t.val * s)).read ω := by
    simpa only [Dipole.scale,resize_resize _ t.property hs] using
      Mode.read_zoom hs hg (Correlation.outer.scale t.val) ω
  simp only [ContinuousMap.smul_apply,ContinuousMap.add_apply,smul_eq_mul,sample,
    ContinuousMap.coe_mk,zoomed hS _ _ hs hg,color]
  change (1/2 : ℝ) * (2 * _ * (η _ * η _) + 2 * _ * (η _ * η _)) =
    factor Δ t G s * ((G (t.val * s))⁻¹ * (Correlation.outer.scale (t.val * s)).read ω)
  have hr : (Correlation.outer.scale t.val).read η =
      η (componentTest 0 (resize Correlation.outer.1 t.val)) *
        η (componentTest 0 (resize Correlation.outer.2 t.val)) +
      η (componentTest 1 (resize Correlation.outer.1 t.val)) *
        η (componentTest 1 (resize Correlation.outer.2 t.val)) := by
    simp [Dipole.scale,Dipole.read,magnetic,Complex.mul_re]
  rw [← mul_add]
  erw [← hr,he,factor]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Detector
end
