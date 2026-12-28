module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Multiplicity.Reference

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial.Mirror

/-! The reference tensor represents the actual mixed spin and
stress measurements on every exterior sphere. -/

open NonGaussian Scaling Fixed
open WardFlux.Single
open Stress.Visible.Spin
open QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {U : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B p q δ : ℝ}
    {G F : ScalarStressKernel 2 (Fin 2)} {c : Part}
    {T W : Family (Primary G Δ 3)} {x : Space G Δ}


theorem component_primary (T : Family (Primary G Δ 3)) (c : Part) :
    component c T ∈ Primary G Δ 3 := by
  cases c
  · exact (Primary G Δ 3).sub_mem (T 0 0).property (T 1 1).property
  · exact (T 0 1).property

theorem reference_visible (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M U K Δ)
    {W : Family (Primary (magneticExtension K) Δ 3)}
    (hw : values W = tensor K Δ B) (c : Part) :
    Visible (magneticExtension K) (Gap.magneticProbe K Δ B) Δ 3 c (component c W) := by
  let v := component c W
  have he : Eigen _ _ 3 v := (component_primary W c).1
  refine ⟨fun t => t^(-(3:ℝ)) • v, ⟨?_,‖v‖,?_⟩,?_,?_⟩
  · intro r t hr ht
    rw [map_smul,he r hr,smul_smul,Real.mul_rpow hr.1.le ht.1.le,
      Real.rpow_neg hr.1.le,mul_comm,mul_inv_cancel_left₀ (Real.rpow_pos_of_pos hr.1 _).ne']
  · intro t ht
    rw [norm_smul_of_nonneg (Real.rpow_nonneg ht.1.le _),mul_comm]
  · simp [v]
  intro t ht a
  have hu : magnify t⁻¹ (0,t • a.outer) = a.outer := by
    funext i
    change t⁻¹ • (t • a.outer i - 0) = a.outer i
    rw [sub_zero,inv_smul_smul₀ ht.1.ne']
  have hd : Function.Injective (Fin.cons (0:Point 2) (t • a.outer)) := by
    refine Fin.cons_injective_iff.mpr ⟨?_,fun _ _ eq =>
      a.outer_distinct (smul_right_injective _ ht.1.ne' eq)⟩
    rintro ⟨i,hi⟩
    exact smul_ne_zero ht.1.ne' (exterior_ne a.outside i) hi
  have hr : ∀ i, 1 < radius (magnify t⁻¹ (0,t • a.outer) i) := by rw [hu]; exact a.outside
  have hv : inversion ∘ a.outer = a.point := funext fun i => inv_twice (a.point i)
  have hx : v = Shear.stressState (magneticExtension K) Δ B (polarization c) :=
    reference_component hν hS h hw c
  rw [Gap.magneticProbe_target,Shear.single_magnify hν hS h (inv_pos.mpr ht.1)
      (polarization c) B a.label (p := (0,t • a.outer)) hd hr,
    hu,inv_inv,sub_eq_add_neg,Real.rpow_add ht.1,hv,
    radialVector,real_inner_smul_left,real_inner_smul_right,vector_eq_state,hx]
  have hs : (∏ i, radius (inversion (a.outer i)) ^ (2*Δ)) = a.scale Δ := by
    change size Δ (inversion ∘ a.outer) = a.scale Δ
    rw [hv]
    rfl
  rw [hs]
  ring

end Insertion.Radial.Mirror

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
