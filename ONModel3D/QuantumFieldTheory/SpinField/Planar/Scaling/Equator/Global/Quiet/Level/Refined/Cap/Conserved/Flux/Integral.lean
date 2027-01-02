module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Flux.Marked
import Mathlib.Tactic.Ring

/-! Weight a joint representative by a continuous velocity on the compact transition shell. This allows rotations and translations in one integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Flux

open Critical QFTInfra.Foundation QFTInfra.CFT Filter MeasureTheory
open Stress (magneticExtension Tensor wardPartial wardPartial_apply)
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Mirror (has_scale flow_outer polarize polarize_single)
open Stress.Multiple.Expansion (outerState)
open Stress.Visible.Spin (Family)
open Stress.WardFlux
open scoped Topology ContDiff RealInnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ d r t s : ℝ} {n : ℕ}
    {x : Point 2} {y : Config 2 n} {v : Space G Δ} {V : Family (Space G Δ)}
    {a b i j : Fin 3}
variable (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)


open Stress.WardFlux.Single
variable {F : ScalarStressKernel 2 (Fin 2)} (R : Representation G F Δ)
    (h : Fields F) (m : Fin 2) (a b : Fin 3) {U : Point 2 → Point 2}

def integrand (U : Point 2 → Point 2) (v : Space G Δ) (z : Point 2) :=
  U z b * R.density m a b v z

variable (hu : Continuous U)
include h hu

theorem dominated : ∃ w : Point 2 → ℝ, Integrable w ∧
    ∀ v : Space G Δ, Integrable (integrand R m a b U v) ∧
      ∀ z, ‖integrand R m a b U v z‖ ≤ w z * ‖v‖ := by
  obtain ⟨C,_,hC⟩ := R.bound m a b
  let w (z : Point 2) := ‖U z b‖ * (‖normal a z‖ * C)
  have hw : Integrable w :=
    (((continuous_apply b).comp hu).norm.mul
      ((normal_smooth a).continuous.norm.mul continuous_const)).integrable_of_hasCompactSupport
      ((normal_compact a).norm.mul_right.mul_left)
  refine ⟨w,hw,fun v => ?_⟩
  have he (z) : ‖integrand R m a b U v z‖ ≤ w z * ‖v‖ := by
    rw [integrand,norm_mul]
    unfold w
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (R.density_bound m a b hC v z) (norm_nonneg _)
  exact ⟨(hw.mul_const ‖v‖).mono' ((((continuous_apply b).comp hu).aestronglyMeasurable).mul
    (R.density_integrable h.smooth m a b v).aestronglyMeasurable) (.of_forall he),he⟩

theorem component : ∃ z : Space G Δ, ∀ v : Space G Δ,
    ⟪z,v⟫ = -(∫ x, integrand R m a b U v x) := by
  obtain ⟨w,hw,he⟩ := dominated R h m a b hu
  let L : Space G Δ →ₗ[ℝ] ℝ :=
    { toFun := fun v => -(∫ x, integrand R m a b U v x)
      map_add' := by
        intro u v
        rw [← neg_add,← integral_add (he u).1 (he v).1]
        refine congrArg Neg.neg (integral_congr_ae (.of_forall fun x => ?_))
        simp only [integrand,Representation.density,Representation.observed,inner_add_right,mul_add]
      map_smul' := by
        intro c v
        simp only [RingHom.id_apply,smul_eq_mul,mul_neg,← integral_const_mul]
        refine congrArg Neg.neg (integral_congr_ae (.of_forall fun x => ?_))
        simp only [integrand,Representation.density,Representation.observed,real_inner_smul_right]
        ring }
  have hl (v) : ‖L v‖ ≤ (∫ z, w z) * ‖v‖ := by
    change ‖-(∫ x, integrand R m a b U v x)‖ ≤ _
    rw [norm_neg,← integral_mul_const]
    exact norm_integral_le_of_norm_le (hw.mul_const _) (.of_forall (he v).2)
  let T := L.mkContinuous _ hl
  exact ⟨(InnerProductSpace.toDual ℝ _).symm T,fun _ => InnerProductSpace.toDual_symm_apply⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Flux
end
