module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Orthogonal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Coefficient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Magnet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Radial.Strong
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-!
# The first magnetic eigenspace has dimension two

The two centered magnetic states are orthonormal. An eigenvector is
determined by its two pairings with them, since the even readings
vanish separately and the remaining odd readings have the single-leg
expansion. This yields the projection formula without a compactness
assumption on the radial semigroup.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd

open Critical Scaling NonGaussian Filter MeasureTheory
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Critical.Interaction hiding radius
open Stress.Geometry Insertion.Radial
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}

namespace Magnet

def level (K : Kernel 2) (Δ : ℝ) : Submodule ℝ (Space (magneticExtension K) Δ) where
  carrier := {x | Eigen (magneticExtension K) Δ Δ x}
  zero_mem' := fun _ _ => by rw [map_zero,smul_zero]
  add_mem' := fun {x y} hx hy s hs => by rw [map_add,hx s hs,hy s hs,smul_add]
  smul_mem' := fun r x hx s hs => by rw [map_smul,hx s hs,smul_comm]

theorem orthonormal (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) :
    Orthonormal ℝ (state K Δ) :=
  orthonormal_iff_ite.mpr (inner hν hS h)

theorem test (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    {x : Space (magneticExtension K) Δ} (hx : Eigen (magneticExtension K) Δ Δ x)
    (i : Fin 2) : ⟪x,state K Δ i⟫_ℝ = ⟪x,base K Δ i⟫_ℝ := by
  have hc := magneticExtension_conformal hν hS h
  have hb := boundedOrbit hν hS h
    (fun m l x _ => congrFun (magneticExtension_spin K m l) x) hc
  have ht := (tendsto_const_nhds (x := x)).inner (𝕜 := ℝ) (limit hν hS h i)
  refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
  filter_upwards [Layer.eventually_unit] with s hs
  exact (Layer.inner_normalized hc hb hx (base K Δ i) hs).symm

theorem detect (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    {x : Space (magneticExtension K) Δ} (hx : Eigen (magneticExtension K) Δ Δ x)
    (hv : ∀ i : Fin 2, ⟪x,state K Δ i⟫_ℝ = 0) : x = 0 := by
  have hc := magneticExtension_conformal hν hS h
  have hb := boundedOrbit hν hS h
    (fun m l x _ => congrFun (magneticExtension_spin K m l) x) hc
  apply inner_vector_ext
  intro a
  rw [inner_zero_left]
  rcases Nat.even_or_odd a.length with ha|ha
  · exact even_orthogonal hν hS h hx a ha
  obtain ⟨c,he⟩ := full_of_conformal hν hS h a.length a.label a.point ha a.distinct
  refine Layer.cancel hc hb hx a c leg (fun i => (test hν hS h hx i).symm.trans (hv i)) ?_
  intro b
  exact Layer.subtract hc hb h.analytic a c center center_nonzero center_inside b
    (he _ b.label b.outer (Layer.centered_outer b))

def projection (K : Kernel 2) (Δ : ℝ) (x : Space (magneticExtension K) Δ) :=
  ∑ i : Fin 2, ⟪x,state K Δ i⟫_ℝ • state K Δ i

theorem projection_mem (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (x : Space (magneticExtension K) Δ) :
    projection K Δ x ∈ level K Δ :=
  Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (eigen hν hS h i)

theorem projection_inner (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (x : Space (magneticExtension K) Δ)
    (i : Fin 2) : ⟪projection K Δ x,state K Δ i⟫_ℝ = ⟪x,state K Δ i⟫_ℝ := by
  simp only [projection,sum_inner,real_inner_smul_left,inner hν hS h,mul_ite,
    mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem eigen_iff (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (x : Space (magneticExtension K) Δ) :
    Eigen (magneticExtension K) Δ Δ x ↔
      x = ∑ i : Fin 2, ⟪x,state K Δ i⟫_ℝ • state K Δ i := by
  change _ ↔ x = projection K Δ x
  constructor
  · intro hx
    have hh := (level K Δ).sub_mem (show x ∈ level K Δ from hx) (projection_mem hν hS h x)
    exact sub_eq_zero.mp (detect hν hS h hh (fun i => by
      rw [inner_sub_left,projection_inner hν hS h,sub_self]))
  intro hx
  rw [hx]
  exact projection_mem hν hS h x

theorem level_eq_span (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) :
    level K Δ = Submodule.span ℝ (Set.range (state K Δ)) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · intro x hx
    rw [(eigen_iff hν hS h x).mp hx]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  rintro _ ⟨i,rfl⟩
  exact eigen hν hS h i

theorem finite (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) :
    FiniteDimensional ℝ (level K Δ) := by
  rw [level_eq_span hν hS h]
  exact FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

theorem dimension (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) :
    Module.finrank ℝ (level K Δ) = 2 := by
  rw [level_eq_span hν hS h, finrank_span_eq_card (orthonormal hν hS h).linearIndependent,
    Fintype.card_fin]

end Magnet

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd
end
