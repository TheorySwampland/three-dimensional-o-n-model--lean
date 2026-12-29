module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Schwarz
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Basic.Base
import Mathlib.Tactic.Ring

/-! An antisymmetric source on the independent pair of angular laws. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Copy

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Uniqueness.Rank.Radial.Angular
open Uniqueness.Rank.Radial.Angular.Lattice (Angle DoubleAngle average scalar tensor tensor_apply)
open Dose.Neutral.Replica (Square difference)
open scoped Topology

private def joint (F : DoubleAngle) : C(SpinConfiguration 2 × SpinConfiguration 2, ℝ) :=
  F.comp ⟨Prod.map (XY.points Site) (XY.points Site),
    (XY.points Site).continuous.prodMap (XY.points Site).continuous⟩

private theorem joint_integrable (ν : Bond.State) (F : DoubleAngle) :
    Integrable (joint F) (ν.toMeasure.prod ν.toMeasure) :=
  (joint F).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)

private def averageMap (ν : Bond.State) : DoubleAngle →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    ({ toFun := average ν
       map_add' := fun F G => integral_add (joint_integrable ν F) (joint_integrable ν G)
       map_smul' := fun c F => integral_smul c (joint F : _ → ℝ) } : DoubleAngle →ₗ[ℝ] ℝ)
    1 (fun F => by
      rw [one_mul]
      change ‖∫ x, joint F x ∂ν.toMeasure.prod ν.toMeasure‖ ≤ ‖F‖
      simpa only [probReal_univ, mul_one] using
        norm_integral_le_of_norm_le_const (μ := ν.toMeasure.prod ν.toMeasure)
          (f := joint F) (.of_forall fun z => F.norm_coe_le_norm _))

private def angle (Y : Bond.Observable) : Angle :=
  ⟨fun x => Y ((XY.points Site).symm x), Y.continuous.comp (XY.points Site).symm.continuous⟩

private theorem angle_apply (Y : Bond.Observable) (x : Site → Circle) :
    angle Y x = Y ((XY.points Site).symm x) := rfl

private def antisymmetric : Bond.Observable →ₗ[ℝ] DoubleAngle where
  toFun Y := (Real.sqrt 2)⁻¹ • (tensor 1 (angle Y) - tensor (angle Y) 1)
  map_add' Y Z := by
    ext x
    simp only [tensor_apply, ContinuousMap.smul_apply, ContinuousMap.sub_apply,
      ContinuousMap.one_apply, angle_apply, ContinuousMap.add_apply,
      smul_eq_mul]
    ring
  map_smul' c Y := by
    ext x
    simp only [tensor_apply, ContinuousMap.smul_apply, ContinuousMap.sub_apply,
      ContinuousMap.one_apply, angle_apply, smul_eq_mul,
      RingHom.id_apply]
    ring

def pair (ν : Bond.State) : Bond.Observable →ₗ[ℝ] DoubleAngle →L[ℝ] ℝ where
  toFun Y := (averageMap ν).comp (ContinuousLinearMap.mul ℝ DoubleAngle (antisymmetric Y))
  map_add' Y Z := by
    ext B
    change averageMap ν (antisymmetric (Y+Z) * B) =
      averageMap ν (antisymmetric Y * B) + averageMap ν (antisymmetric Z * B)
    rw [map_add, add_mul, map_add]
  map_smul' c Y := by
    ext B
    change averageMap ν (antisymmetric (c • Y) * B) = c * averageMap ν (antisymmetric Y * B)
    rw [map_smul, smul_mul_assoc, map_smul, smul_eq_mul]

private theorem mean_angle_mul (ν : Bond.State) (Y : Bond.Observable) (a : Angle) :
    Lattice.mean ν (angle Y * a) = pairer ν Y a := by
  rw [pairer_apply]
  simp only [Lattice.mean, ContinuousMap.mul_apply, angle_apply, Homeomorph.symm_apply_apply,
    pairing, Response.observable, ContinuousMap.comp_apply]
  rfl

theorem split (ν : Bond.State) (Y : Bond.Observable) (a b : Angle) :
    pair ν Y (tensor a b) =
      (Real.sqrt 2)⁻¹ * (scalar ν a * pairer ν Y b - pairer ν Y a * scalar ν b) := by
  change averageMap ν ((Real.sqrt 2)⁻¹ • (tensor 1 (angle Y) - tensor (angle Y) 1) *
    tensor a b) = _
  rw [smul_mul_assoc, sub_mul, map_smul, map_sub, smul_eq_mul,
    Lattice.tensor_mul, Lattice.tensor_mul, one_mul, one_mul]
  change (Real.sqrt 2)⁻¹ * (average ν (tensor a (angle Y * b)) -
    average ν (tensor (angle Y * a) b)) = _
  rw [Lattice.mean_tensor, Lattice.mean_tensor, mean_angle_mul, mean_angle_mul]
  rfl

theorem center_eq (ν : Bond.State) (Y : Bond.Observable) :
    pair ν (center ν Y) = pair ν Y := by
  have he (c : ℝ) : antisymmetric (ContinuousMap.const _ c : Bond.Observable) = 0 := by
    ext x
    simp [antisymmetric, tensor_apply, angle_apply]
  ext B
  change averageMap ν (antisymmetric (Y - ContinuousMap.const _ _) * B) = _
  rw [map_sub, he, sub_zero]
  rfl

private theorem free_nonneg {β : ℝ} (hβ : 0 ≤ β) {B : DoubleAngle} (hB : Square B) :
    0 ≤ average (XY.freeState β) B := by
  have ht := XY.tendsto_freeLaw hβ eventually_subset_box
  exact ge_of_tendsto (((Lattice.continuous_average B).tendsto _).comp ht)
    (Eventually.of_forall fun n => Lattice.finite_nonneg hβ (box n) hB)

theorem sign_test {β : ℝ} (hβ : 0 ≤ β) (p : XY.Charge Site) {B : DoubleAngle}
    (hB : Square B) :
    pair (XY.freeState β) (Response.observable (Lattice.test p)) B ≤ 0 := by
  have he : antisymmetric (Response.observable (Lattice.test p)) =
      -(2 * (Real.sqrt 2)⁻¹) • difference p := by
    ext x
    simp only [antisymmetric, LinearMap.coe_mk, AddHom.coe_mk, tensor_apply,
      ContinuousMap.smul_apply, ContinuousMap.sub_apply, ContinuousMap.one_apply,
      angle_apply, Response.observable, ContinuousMap.comp_apply, Homeomorph.apply_symm_apply,
      difference, ContinuousMap.coe_mk, Lattice.test, smul_eq_mul]
    ring
  change averageMap (XY.freeState β) (antisymmetric (Response.observable (Lattice.test p)) * B) ≤ 0
  rw [he, smul_mul_assoc, map_smul, smul_eq_mul]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
    (free_nonneg hβ ((Dose.Neutral.Replica.square_difference p).mul hB))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Copy
end
