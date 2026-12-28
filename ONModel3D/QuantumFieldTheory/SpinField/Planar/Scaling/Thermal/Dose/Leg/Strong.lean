module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Limit

/-! At one recovered law the normalized odd word converges strongly to
its two magnetic coordinates. The single-leg limit needs continuity
only at separated configurations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg

open Critical Critical.Interaction Filter MeasureTheory Stress
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Insertion.Radial
open Stress.Fusion.Odd
open Stress.Fusion.Odd.Magnet (base approach leg projection)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ : ℝ}

namespace Geometry

variable (h : Geometry K Δ) (hf : Full K Δ) (a : Word) (ha : _root_.Odd a.length)
include h hf ha

theorem strong :
    Tendsto (fun s => Layer.normalized (magneticExtension K) Δ s
      (vector (magneticExtension K) Δ a)) (𝓝[>] 0)
      (𝓝 (∑ i, coefficient K Δ a.label a.point i • Magnet.state K Δ i)) := by
  let c := coefficient K Δ a.label a.point
  have hr : Tendsto (fun s => Layer.normalized (magneticExtension K) Δ s
      (Layer.remainder (magneticExtension K) Δ a c leg)) (𝓝[>] 0) (𝓝 0) := by
    refine Layer.remainder_limit h.conformal h.bounded a c leg ?_
    intro b
    have hl := (hf.canonical h.pair a.label ha a.distinct
      b.label (Layer.centered_outer b)).const_mul (b.scale Δ)⁻¹
    have hu := tendsto_finsetSum Finset.univ fun i _ => (h.read i b).const_mul (c i)
    have he : (b.scale Δ)⁻¹ * (∑ i, c i * Layer.readZero K b i) =
        ∑ i, c i * ((b.scale Δ)⁻¹ * Layer.readZero K b i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    have hm := hl.sub hu
    rw [← he] at hm
    have hz : ∀ i, K (b.length+1) (Fin.append b.label (single i))
        (Fin.append b.outer (site 0)) = Layer.readZero K b i := fun _ => rfl
    simp only [hz,show coefficient K Δ a.label a.point = c from rfl,sub_self] at hm
    refine hm.congr' ?_
    filter_upwards [Layer.eventually_unit] with s hs
    simp only [Layer.remainder,map_sub,map_sum,map_smul,inner_sub_right,inner_sum,
      real_inner_smul_right,Layer.normalized_read h.conformal h.bounded a b hs,approach,base]
  have ht := hr.add (tendsto_finsetSum Finset.univ fun i _ => (h.limit i).const_smul (c i))
  rw [zero_add] at ht
  refine ht.congr fun s => ?_
  simp only [Layer.remainder,map_sub,map_sum,map_smul,approach,base,sub_add_cancel]

theorem coordinate (i : Fin 2) :
    coefficient K Δ a.label a.point i =
      ⟪vector (magneticExtension K) Δ a,Magnet.state K Δ i⟫_ℝ := by
  have ht := (h.strong hf a ha).inner (𝕜 := ℝ) (tendsto_const_nhds (x := Magnet.state K Δ i))
  simp only [sum_inner,real_inner_smul_left,orthonormal_iff_ite.mp h.orthonormal,mul_ite,
    mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at ht
  refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
  filter_upwards [Layer.eventually_unit] with s hs
  have hh := Layer.inner_normalized h.conformal h.bounded (h.eigen i)
    (vector (magneticExtension K) Δ a) hs
  exact (real_inner_comm ..).trans (hh.symm.trans (real_inner_comm ..))

theorem projection_limit :
    Tendsto (fun s => Layer.normalized (magneticExtension K) Δ s
      (vector (magneticExtension K) Δ a)) (𝓝[>] 0)
      (𝓝 (projection K Δ (vector (magneticExtension K) Δ a))) := by
  simpa only [h.coordinate hf a ha,projection] using h.strong hf a ha

end Geometry

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg
end
