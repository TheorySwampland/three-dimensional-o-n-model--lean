module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Heat.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Heat.Reconstruction
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Compact

/-! Along a mesh witnessing a cluster law the second moment of each
dilated probe is fixed by the full scale ratio. The density supplies
the cell volume and the complex pair counts both spin components. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Heat

open Critical Collision Filter MeasureTheory NonGaussian
open Collision.Radial (density)
open scoped Topology

theorem reads {ν : State} {S : LatticeFamily} {p : RealTest} {Δ : ℝ} {μ : FieldLaw 2}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hr : ∀ r : Spacing, Tendsto (fun a => probeNorm ν S p (Dilation.mesh r a) /
      probeNorm ν S p a) atBot (𝓝 (r.val ^ Δ))) (hm : μ ∈ clusterLaws ν S p) :
    Reads p Δ μ := by
  obtain ⟨a,ha,hl⟩ := cluster_limit hν hS hp hm
  have ht := Ratio.tendsto_atBot_of_vanishing ha
  intro r
  have he : r.val ^ 3 * Real.sqrt
      (∫ ω, (ω (componentTest 0 (Dilation.probe r p))) ^ 2 ∂μ.toMeasure) = r.val ^ Δ := by
    refine tendsto_nhds_unique_of_eventuallyEq
      ((tendsto_probe_factor hS hl (Dilation.probe r p)).const_mul _) ((hr r).comp ht) ?_
    filter_upwards [ht.eventually (probe_pos hν hS hp)] with j hj
    simp only [Function.comp_apply,probeUnit,dite_eq_left hj,Dilation.norm ν hS,
      div_eq_mul_inv,mul_assoc]
    rw [mul_comm (probeNorm ν S p (a j))⁻¹]
  rw [pair,windowPair,two_mul Δ,Real.rpow_add r.property,← sq,← he,mul_pow,
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  simp only [density,componentTest,map_smul,smul_eq_mul,← sq,mul_pow,integral_const_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Heat
