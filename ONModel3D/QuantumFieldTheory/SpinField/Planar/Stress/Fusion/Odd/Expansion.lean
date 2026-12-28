module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Projection

/-!
# The first odd term is the two-dimensional projection

The same two coefficients describe the normalized radial limit,
pairing with the two center states, and the far-leg asymptotic in
any fixed nonzero direction.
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

theorem strong (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (a : Word) (ha : _root_.Odd a.length) :
    Tendsto (fun s => Layer.normalized (magneticExtension K) Δ s
      (vector (magneticExtension K) Δ a)) (𝓝[>] 0)
      (𝓝 (∑ i, coefficient K Δ a.label a.point i • state K Δ i)) := by
  have hc := magneticExtension_conformal hν hS h
  have hb := boundedOrbit hν hS h
    (fun m l x _ => congrFun (magneticExtension_spin K m l) x) hc
  let c := coefficient K Δ a.label a.point
  have hr : Tendsto (fun s => Layer.normalized (magneticExtension K) Δ s
      (Layer.remainder (magneticExtension K) Δ a c leg)) (𝓝[>] 0) (𝓝 0) := by
    refine Layer.remainder_limit hc hb a c leg fun b =>
      Layer.subtract hc hb h.analytic a c center center_nonzero center_inside b ?_
    exact (full_of_conformal hν hS h).canonical h.normalization a.label ha a.distinct
      b.label (Layer.centered_outer b)
  have ht := hr.add (tendsto_finsetSum Finset.univ fun i _ =>
    (limit hν hS h i).const_smul (c i))
  rw [zero_add] at ht
  refine ht.congr fun s => ?_
  simp only [Layer.remainder, map_sub,map_sum,map_smul,approach,base,sub_add_cancel]

theorem coefficient_eq_inner (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (a : Word) (ha : _root_.Odd a.length)
    (i : Fin 2) :
    coefficient K Δ a.label a.point i = ⟪vector (magneticExtension K) Δ a,state K Δ i⟫_ℝ := by
  have hc := magneticExtension_conformal hν hS h
  have hb := boundedOrbit hν hS h
    (fun m l x _ => congrFun (magneticExtension_spin K m l) x) hc
  have ht := (strong hν hS h a ha).inner (𝕜 := ℝ) (tendsto_const_nhds (x := state K Δ i))
  simp only [sum_inner,real_inner_smul_left,inner hν hS h,mul_ite,
    mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at ht
  refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
  filter_upwards [Layer.eventually_unit] with s hs
  have hh := Layer.inner_normalized hc hb (eigen hν hS h i)
    (vector (magneticExtension K) Δ a) hs
  exact (real_inner_comm ..).trans (hh.symm.trans (real_inner_comm ..))

theorem coefficient_inverted (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (a : Word) (ha : _root_.Odd a.length)
    (i : Fin 2) :
    coefficient K Δ a.label a.point i = (a.scale Δ)⁻¹ * Layer.readZero K a i := by
  have hc := magneticExtension_conformal hν hS h
  have hb := boundedOrbit hν hS h
    (fun m l x _ => congrFun (magneticExtension_spin K m l) x) hc
  rw [coefficient_eq_inner hν hS h a ha]
  have ht := (tendsto_const_nhds (x := vector (magneticExtension K) Δ a)).inner (𝕜 := ℝ)
    (limit hν hS h i)
  exact tendsto_nhds_unique ht (Layer.one_limit hc hb h.analytic center center_nonzero
    center_inside i a)

theorem strong_projection (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (a : Word) (ha : _root_.Odd a.length) :
    Tendsto (fun s => Layer.normalized (magneticExtension K) Δ s
      (vector (magneticExtension K) Δ a)) (𝓝[>] 0)
      (𝓝 (projection K Δ (vector (magneticExtension K) Δ a))) := by
  simpa only [coefficient_eq_inner hν hS h a ha,projection] using strong hν hS h a ha

theorem far (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (a : Word) (ha : _root_.Odd a.length)
    (i : Fin 2) {u : Point 2} (hu : u ≠ 0) :
    Tendsto (fun r : ℝ => r ^ (2 * Δ) * K (1+a.length) (Fin.append (single i) a.label)
      (Fin.append (site (r • u)) a.point)) atTop
      (𝓝 (⟪vector (magneticExtension K) Δ a,state K Δ i⟫_ℝ * radius u ^ (-2 * Δ))) := by
  rw [← coefficient_eq_inner hν hS h a ha]
  exact (full_of_conformal hν hS h).ray h.normalization h.primary a.label ha a.distinct i hu

end Magnet

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd
end
