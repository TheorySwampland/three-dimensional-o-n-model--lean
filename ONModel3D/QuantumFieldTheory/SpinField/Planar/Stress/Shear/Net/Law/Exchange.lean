module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Probe

/-! Interchange the two field colours and the two reports at each
site by measure-preserving involutions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law

open Critical Scaling Scaling.Collision Scaling.FirstZero MeasureTheory Filter
open scoped Topology InnerProductSpace
open QFTInfra.Foundation Fixed.Construction Fixed.Construction.Mesh
open Fixed.Construction.Response.Root (Weight)
open Fixed.Construction.Posterior
open Critical.Interaction (OrthogonalLaw)
open ProbabilityTheory

def exchangeLabel : Equiv.Perm (Fin 2) := Equiv.swap 0 1

def exchangeTest : SpinTest 2 →L[ℝ] SpinTest 2 :=
  let U := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ exchangeLabel
  SchwartzMap.postcompCLM U.toContinuousLinearEquiv.toContinuousLinearMap

theorem exchange_component (i : Fin 2) (f : RealTest) :
    exchangeTest (componentTest i f) = componentTest (N := 2) (exchangeLabel i) f := by
  apply SchwartzMap.ext
  intro x
  change LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ exchangeLabel (f x • EuclideanSpace.single i 1)
    = f x • EuclideanSpace.single (exchangeLabel i) 1
  rw [map_smul, EuclideanSpace.piLpCongrLeft_single]

theorem exchange_twice (f : SpinTest 2) : exchangeTest (exchangeTest f) = f := by
  conv_lhs => rw [← sum_component_project f]
  rw [map_sum,map_sum]
  refine (Finset.sum_congr rfl (fun j _ => ?_)).trans (sum_component_project f)
  change Fin 2 at j
  rw [exchange_component,exchange_component,exchangeLabel,Equiv.swap_apply_self]

def exchange : Field 2 ≃ᵐ Field 2 where
  toFun ω := ω.comp exchangeTest
  invFun ω := ω.comp exchangeTest
  left_inv ω := by
    apply ContinuousLinearMap.ext
    intro f
    exact congrArg ω (exchange_twice f)
  right_inv ω := by
    apply ContinuousLinearMap.ext
    intro f
    exact congrArg ω (exchange_twice f)
  measurable_toFun := (exchangeTest.precomp ℝ).continuous.measurable
  measurable_invFun := (exchangeTest.precomp ℝ).continuous.measurable

variable {μ : FieldLaw 2}

theorem exchange_preserving (h : OrthogonalLaw μ) :
    MeasurePreserving exchange μ.toMeasure μ.toMeasure := by
  refine ⟨exchange.measurable, ?_⟩
  exact congrArg ProbabilityMeasure.toMeasure
    (h (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ exchangeLabel))

theorem exchange_eval (ω : Field 2) (i : Fin 2) (f : RealTest) :
    exchange ω (componentTest i f) = ω (componentTest (exchangeLabel i) f) :=
  congrArg ω (exchange_component i f)

theorem exchange_probe (hm : HasProducts μ) (ho : OrthogonalLaw μ) (f g : RealTest) :
    ∀ᵐ ω ∂μ.toMeasure, probe hm f g 0 (exchange ω) = probe hm f g 1 ω := by
  filter_upwards [(exchange_preserving ho).quasiMeasurePreserving.ae
    (product_ae hm ![componentTest 0 f,componentTest 0 g]),
    product_ae hm ![componentTest 1 f,componentTest 1 g]] with ω hu hv
  refine hu.trans (Eq.trans ?_ hv.symm)
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrArg₂ (· * ·) (exchange_eval ω 0 f) (exchange_eval ω 0 g)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
