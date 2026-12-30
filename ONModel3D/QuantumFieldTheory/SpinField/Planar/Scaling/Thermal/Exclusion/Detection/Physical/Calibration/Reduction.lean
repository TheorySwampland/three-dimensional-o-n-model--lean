module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Heat.Sandwich
import Mathlib.Tactic.Linarith

/-! Compression of genuine complex readings to the real wall plane
preserves the operator bound and both adjoint matrix coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration

open Filter MeasureTheory StatisticalMechanics NonGaussian
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Plane (Whole)
open Equator.Plane.Bridge (Config)
open Equator.Rigid.Special.Axis.Dilation.Reality
open Positive.Cross.Plane (State)
open ContinuousLinearMap (adjoint adjoint_inner_left)
open scoped InnerProductSpace

variable {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)

theorem upright_fixed (x : State) : (whole ν).act (upright hν x) = upright hν x := by
  apply Subtype.ext
  apply Lp.ext
  refine (square_ae ν.toMeasure (upright hν x).val).trans ?_
  filter_upwards [upright_ae hν x] with σ hσ
  rw [hσ,Complex.conj_ofReal]

theorem upright_inner (x y : State) :
    ⟪x,y⟫_ℝ = (⟪upright hν x,upright hν y⟫_ℂ).re := by
  have h := norm_add_sq (𝕜 := ℂ) (upright hν x) (upright hν y)
  rw [← map_add,LinearIsometry.norm_map,LinearIsometry.norm_map,
    LinearIsometry.norm_map,RCLike.re_eq_complex_re] at h
  linarith only [h,norm_add_sq_real x y]

theorem row_inner (x : State) (y : Whole ν) :
    ⟪x,row hν y⟫_ℝ = (⟪upright hν x,y⟫_ℂ).re := by
  have he : (⟪upright hν x,(whole ν).act y⟫_ℂ).re = (⟪upright hν x,y⟫_ℂ).re := by
    conv_lhs => rw [← upright_fixed hν x,(whole ν).inner_eq]
    exact inner_re_symm (𝕜 := ℂ) y (upright hν x)
  rw [upright_inner hν,upright_row]
  erw [inner_smul_right (upright hν x) (y + (whole ν).act y) (1/2 : ℂ),inner_add_right]
  rw [show (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) by norm_num,
    Complex.re_ofReal_mul,Complex.add_re,he]
  ring

def realPlane (T : Whole ν →L[ℂ] Whole ν) : State →L[ℝ] State :=
  (row hν).comp ((T.restrictScalars ℝ).comp (upright hν).toContinuousLinearMap)

theorem realPlane_apply (T : Whole ν →L[ℂ] Whole ν) (x : State) :
    realPlane hν T x = row hν (T (upright hν x)) := rfl

theorem realPlane_norm (T : Whole ν →L[ℂ] Whole ν) : ‖realPlane hν T‖ ≤ ‖T‖ := by
  refine (realPlane hν T).opNorm_le_bound (norm_nonneg T) fun x => ?_
  rw [realPlane_apply]
  refine ((row hν).le_of_opNorm_le (row_norm hν) _).trans ?_
  rw [one_mul]
  exact (T.le_opNorm _).trans_eq (congrArg (‖T‖ * ·) ((upright hν).norm_map x))

theorem realPlane_inner (T : Whole ν →L[ℂ] Whole ν) (x y : State) :
    ⟪x,realPlane hν T y⟫_ℝ = (⟪upright hν x,T (upright hν y)⟫_ℂ).re :=
  row_inner hν _ _

theorem realPlane_adjoint (T : Whole ν →L[ℂ] Whole ν) :
    adjoint (realPlane hν T) = realPlane hν (adjoint T) := by
  refine ContinuousLinearMap.ext fun x => ext_inner_right ℝ fun y => ?_
  rw [adjoint_inner_left,realPlane_inner,real_inner_comm,realPlane_inner,
    ContinuousLinearMap.adjoint_inner_right]
  exact inner_re_symm (𝕜 := ℂ) (upright hν x) (T (upright hν y))

variable (W : Ultrafilter (ℕ × ℕ)) (X : Ultra.operators Wave.Layer)

def reduction (i : ℕ) : State →L[ℝ] State := realPlane hν (Edge.rowWeak ν W i X)

theorem reduction_norm {K : ℝ} (hK : ∀ p, ‖X.val p‖ ≤ K) (i : ℕ) :
    ‖reduction hν W X i‖ ≤ K :=
  (realPlane_norm hν _).trans (Edge.genuine_bound ν W X hK i)

theorem reduction_adjoint (i : ℕ) :
    adjoint (reduction hν W X i) = reduction hν W (Recover.dagger X) i := by
  rw [reduction,reduction,Edge.Heat.rowWeak_dagger,ContinuousLinearMap.star_eq_adjoint,
    realPlane_adjoint]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration
end
