module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Integral.Map
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Determinant

/-! Independent chart transfers act diagonally on the full finite
configuration. The determinant factors without a choice of ordering. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open QFTInfra.Foundation (Point)
open Filter MeasureTheory Set
open scoped Topology Classical

namespace Integral

variable {D E : Set (Point 2)} {T S : Point 2 → Point 2} {w v : Point 2 → ℝ}

variable {n : ℕ} {U : Fin n → Set (Point 2)}
  {φ : Fin n → Point 2 → Point 2} {r : Fin n → Point 2 → ℝ}
  (h : ∀ i, Valid (U i) (φ i) (r i))

abbrev Config (n : ℕ) := Fin n → Point 2

def region (U : Fin n → Set (Point 2)) : Set (Config n) := {x | ∀ i, x i ∈ U i}

def send (φ : Fin n → Point 2 → Point 2) (x : Config n) : Config n := fun i => φ i (x i)

def jac (φ : Fin n → Point 2 → Point 2) (x : Config n) : Config n →L[ℝ] Config n :=
  ContinuousLinearMap.pi fun i => (fderiv ℝ (φ i) (x i)).comp (ContinuousLinearMap.proj i)

theorem region_measurable (hu : ∀ i, MeasurableSet (U i)) : MeasurableSet (region U) := by
  rw [region,Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => (measurable_pi_apply i) (hu i)

theorem send_image (U : Fin n → Set (Point 2)) (φ : Fin n → Point 2 → Point 2) :
    send φ '' region U = region (fun i => φ i '' U i) := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact fun i => ⟨x i,hx i,rfl⟩
  intro hy
  change ∀ i, ∃ x ∈ U i, φ i x = y i at hy
  choose x hx he using hy
  exact ⟨x,hx,funext he⟩

include h

theorem injective : InjOn (send φ) (region U) :=
  fun _ hx _ hy he => funext fun i => (h i).injective (hx i) (hy i) (congrFun he i)

theorem derivative (x : Config n) (hx : x ∈ region U) :
    HasFDerivWithinAt (send φ) (jac φ x) (region U) x := by
  refine HasFDerivAt.hasFDerivWithinAt (hasFDerivAt_pi.mpr fun i => ?_)
  exact ((h i).diff _ (hx i)).hasFDerivAt.comp x (hasFDerivAt_apply i _)

theorem jacobian (x : Config n) (hx : x ∈ region U) :
    |(jac φ x).det| = ∏ i, (r i (x i))^3 := by
  have hd : (jac φ x).det = ∏ i, (fderiv ℝ (φ i) (x i)).det :=
    LinearMap.det_pi fun i => (fderiv ℝ (φ i) (x i)).toLinearMap
  rw [hd,Finset.abs_prod]
  exact Finset.prod_congr rfl fun i _ => (h i).jac _ (hx i)

theorem change_all (hu : ∀ i, MeasurableSet (U i)) (f : Config n → ℝ) :
    (∫ y in send φ '' region U, f y) =
      ∫ x in region U, (∏ i, (r i (x i))^3) * f (send φ x) := by
  have he := region_measurable hu
  refine (integral_image_eq_integral_abs_det_fderiv_smul volume he
    (derivative h) (injective h) f).trans ?_
  refine setIntegral_congr_fun he fun x hx => ?_
  rw [jacobian h _ hx,smul_eq_mul]

end Integral

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
