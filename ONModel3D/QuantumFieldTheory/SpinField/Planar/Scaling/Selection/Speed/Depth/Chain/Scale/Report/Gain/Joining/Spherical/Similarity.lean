module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.State
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.State
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Transformation.Similarity.Test
public import NonzeroQFT.AngularVolume

/-! Scalar similarity covariance passes through compact moments to finite-dimensional laws by cancellation of the product Jacobian. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Spherical

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel)
open Stress.Shear.Net
open Stress.Shear.Positive (vacuum)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

open Critical.Interaction (Conformal)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (rotationConfigEquiv measurePreserving_rotationConfigEquiv ae_injective_config)
open Transformation.Similarity (test test_apply test_compact)

variable {n : ℕ} (U : Matrix (Fin 3) (Fin 3) ℝ) (hU : U.transpose * U = 1)
    (b : Point 2) (r : Spacing)

include hU in
private theorem similarity_integral (F : Config 2 n → ℝ) :
    (∫ y, F y) = ∫ x : Config 2 n, r.val^(3*n) *
      F (fun i => r.val • U.mulVec (x i) + b) := by
  let e := rotationConfigEquiv (n := n) U hU
  let u : Config 2 n := fun _ => b
  rw [← integral_add_right_eq_self _ u,scale_integral _ r]
  exact ((measurePreserving_rotationConfigEquiv (n := n) U hU).integral_comp'
    (f := e.toHomeomorph.toMeasurableEquiv) (fun x => r.val^(3*n) * F (r.val • x + u))).symm

private theorem cancel (Δ : ℝ) (n : ℕ) :
    r.val^(3*n) * r.val ^ (-(n:ℝ) * Δ) * (r.val^(Δ-3))^n = 1 := by
  rw [← Real.rpow_natCast r.val (3*n),← Real.rpow_mul_natCast r.property.le,
    ← Real.rpow_add r.property,← Real.rpow_add r.property]
  rw [show ((3*n:ℕ):ℝ) + (-(n:ℝ) * Δ) + (Δ-3)*n = 0 by push_cast; ring,
    Real.rpow_zero]

variable {G : Reference.Source}

theorem similarity_power (hm : Reference.Generates G Q) (h : RepresentsCompactMoments Q K)
    (hk : Conformal K Δ) (f : SpinTest 2) (hf : HasCompactSupport ⇑f) (n : ℕ) :
    (∫ ω, (ω f)^n ∂Q.toMeasure) = ∫ ω, (ω (test U hU b r Δ f))^n ∂Q.toMeasure := by
  refine component_powers (products hm) f _ n fun a => ?_
  let g := test U hU b r Δ f
  have hg := test_compact U hU b r Δ hf
  rw [FirstZero.Ball.RealWord,FirstZero.Ball.RealWord,
    (h _ a _ (fun i => hasCompactSupport_projectTest hf (a i))).2,
    (h _ a _ (fun i => hasCompactSupport_projectTest hg (a i))).2]
  conv_rhs => rw [similarity_integral U hU b r]
  refine integral_congr_ae ?_
  filter_upwards [ae_injective_config n] with x hx
  have he (i : Fin n) : projectTest (N := 2) (a i) g (r.val • U.mulVec (x i) + b) =
      r.val^(Δ-3) * projectTest (N := 2) (a i) f (x i) := by
    change test U hU b r Δ f (r.val • U.mulVec (x i) + b) (a i) = _
    rw [test_apply]
    rfl
  rw [(hk n a x hx).1 U b r.val hU r.property]
  simp only [show test U hU b r Δ f = g from rfl,he,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  calc
    _ = (r.val^(3*n) * r.val ^ (-(n:ℝ) * Δ) * (r.val^(Δ-3))^n) *
        (K n a x * ∏ i, projectTest (N := 2) (a i) f (x i)) := by rw [cancel,one_mul]
    _ = _ := by ring

theorem similarity_law (hm : Reference.Generates G Q) (h : RepresentsCompactMoments Q K)
    (hk : Conformal K Δ) (f : Fin n → SpinTest 2) (hf : ∀ i, HasCompactSupport ⇑(f i)) :
    SameLaw Q f (fun i => test U hU b r Δ (f i)) := by
  apply law_powers hm
  intro a k
  rw [show (∑ i, a i • test U hU b r Δ (f i)) = test U hU b r Δ (∑ i, a i • f i)
    by simp only [map_sum,map_smul]]
  exact similarity_power U hU b r hm h hk _
    (Transformation.Vector.sum_supported hf (fun _ => Set.subset_univ _) a Finset.univ).1 k

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
