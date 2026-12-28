module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Multiplicity.Weak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Multiplicity.Residual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Odd.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Eigen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Shear

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial.Mirror

/-! Embedding the distinguished spin-two tensor into the common
primary space and projecting away that copy. The orthogonal remainder
has identically zero pairings with all nine reference entries. -/

open NonGaussian Scaling Fixed
open WardFlux.Single hiding action
open Stress.Visible.Spin
open QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {U : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B p q δ : ℝ}
    {G F : ScalarStressKernel 2 (Fin 2)} {c : Part}
    {T W : Family (Primary G Δ 3)} {x : Space G Δ}

theorem reference (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M U K Δ)
    (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (hb : BoundedOrbit (magneticExtension K) Δ)
    (hw : WeakTensor (magneticExtension K) Δ (tensor K Δ B)) :
    ∃ W, Covariant (angles hc hb 3) W ∧ values W = tensor K Δ B := by
  refine covariant_of_weak hc hb (tensor_symmetric _ _ _) (tensor_trace hν hS h B) hw ?_
  intro a b t ht
  rw [tensor_eigen hν hS h B ht,Real.rpow_ofNat]

theorem residual_component (c : Part) (T W : Family (Primary G Δ 3)) (d : ℝ) :
    component c (residual T W d) = component c T - d • component c W := by
  cases c
  · simp only [component,residual,Submodule.coe_sub,Submodule.coe_smul]
    module
  · rfl

theorem reference_component (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M U K Δ)
    {W : Family (Primary (magneticExtension K) Δ 3)}
    (hw : values W = tensor K Δ B) (c : Part) :
    component c W = Shear.stressState (magneticExtension K) Δ B (polarization c) := by
  have he (i j : Fin 3) : (W i j).val =
      Shear.stressState (magneticExtension K) Δ B (part i j) :=
    congrFun (congrFun hw i) j
  cases c
  · rw [component,he,he]
    have hd : polarization .diagonal = part 0 0 + (-1:ℝ) • part 1 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [polarization,part,Splitting.symmetricPart,Matrix.single_apply]
    refine tendsto_nhds_unique ((Shear.strong_of_scaling hν hS h (part 0 0) B).sub
      (Shear.strong_of_scaling hν hS h (part 1 1) B))
      ((Shear.strong_of_scaling hν hS h (polarization .diagonal) B).congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
    have hr' : 0 < r ∧ r < 1 := hr
    simp only [Shear.splitState,dite_eq_left hr',combine,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sub_smul]
    congr 1
    rw [hd,coefficient,coefficient,coefficient,weight_add,weight_smul]
    ring
  · have hs : polarization .shear = part 0 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [polarization,part,Splitting.symmetricPart,Matrix.single_apply]
    rw [component,he,hs]

theorem residual_of_identifies
    (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hw : Covariant (angles hc hb 3) W)
    (hi : Identifies hc hb c x) :
    ∃ d : ℝ, ∃ J, Covariant (angles hc hb 3) J ∧ Orthogonal J W ∧
      component c J = x - d • component c W := by
  obtain ⟨_,_,T,hT,he,_⟩ := hi
  refine ⟨projection T W,_,residual_covariant hT hw _,residual_orthogonal hT hw,?_⟩
  rw [residual_component,he]

end Insertion.Radial.Mirror

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
