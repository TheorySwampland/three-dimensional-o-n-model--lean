module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Expansion

/-!
# The cutoff at the first magnetic energy

At the cutoff the orthogonal complement of the two center states
is fixed by every radial dilation. Below the cutoff the entire
subspace is fixed. The proof uses bounded backward orbits directly.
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

variable {G : ScalarStressKernel 2 (Fin 2)} {p : ℝ}

private theorem band_annihilate (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    {x w : Space G Δ} (hx : x ∈ Band G Δ Δ)
    (hw : Tendsto (fun s => Layer.normalized G Δ s w) (𝓝[>] 0) (𝓝 0)) :
    ⟪x,w⟫_ℝ = 0 := by
  have ht := hw.norm.const_mul ‖x‖
  rw [norm_zero,mul_zero] at ht
  refine abs_nonpos_iff.mp (ge_of_tendsto ht ?_)
  filter_upwards [Layer.eventually_unit] with t h
  refine (band_estimate hc hb hx h w).trans_eq ?_
  rw [Layer.normalized,smul_apply,norm_smul_of_nonneg
    (inv_pos.mpr (Real.rpow_pos_of_pos h.1 Δ)).le,Real.rpow_neg h.1.le,mul_assoc]

theorem fixed_of_orthogonal (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    {x : Space (magneticExtension K) Δ} (hx : x ∈ Band (magneticExtension K) Δ Δ)
    (hu : ∀ i : Fin 2, ⟪x,state K Δ i⟫_ℝ = 0) : Eigen (magneticExtension K) Δ 0 x := by
  have hc := magneticExtension_conformal hν hS h
  have hb := boundedOrbit hν hS h
    (fun m l x _ => congrFun (magneticExtension_spin K m l) x) hc
  intro r hr
  rw [Real.rpow_zero,one_smul]
  apply inner_vector_ext
  intro a
  rcases Nat.even_or_odd a.length with ha|ha
  · have h₀ := band_annihilate hc hb hx (stationary_difference hc hb (even_stationary hν hS h a ha) hr)
    rw [inner_sub_right,← flow_symm hc hb hr] at h₀
    exact (sub_eq_zero.mp h₀).symm
  let v := vector (magneticExtension K) Δ a
  have hp : Eigen (magneticExtension K) Δ Δ (projection K Δ v) := projection_mem hν hS h v
  have hv : Tendsto (fun s => Layer.normalized (magneticExtension K) Δ s (v - projection K Δ v))
      (𝓝[>] 0) (𝓝 0) := by
    have ht := (strong_projection hν hS h a ha).sub_const (projection K Δ v)
    rw [show projection K Δ (vector (magneticExtension K) Δ a) - projection K Δ v = 0 from
      sub_self _] at ht
    refine ht.congr' ?_
    filter_upwards [Layer.eventually_unit] with s hs
    rw [map_sub,Layer.normalized,smul_apply,smul_apply,hp s hs,inv_smul_smul₀
      (Real.rpow_pos_of_pos hs.1 _).ne']
  have hz (y) (hy : y ∈ Band (magneticExtension K) Δ Δ)
      (hh : ∀ i : Fin 2, ⟪y,state K Δ i⟫_ℝ = 0) : ⟪y,v⟫_ℝ = 0 := by
    have ht := band_annihilate hc hb hy hv
    simpa only [inner_sub_right,projection, inner_sum,real_inner_smul_right,hh,
      mul_zero,Finset.sum_const_zero,sub_zero] using ht
  exact (hz _ (band_invariant hc hb hr Δ x hx)
    (fun i => by rw [flow_symm hc hb hr,eigen hν hS h i r hr,real_inner_smul_right,hu,mul_zero])).trans
      (hz x hx hu).symm

theorem split (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    {x : Space (magneticExtension K) Δ} (hx : x ∈ Band (magneticExtension K) Δ Δ) :
    Eigen (magneticExtension K) Δ 0 (x - projection K Δ x) := by
  have hp : Eigen (magneticExtension K) Δ Δ (projection K Δ x) := projection_mem hν hS h x
  exact fixed_of_orthogonal hν hS h ((Band _ _ _).sub_mem hx hp.band)
    (fun i => by rw [inner_sub_left,projection_inner hν hS h,sub_self])

theorem below (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hp : p < Δ)
    {x : Space (magneticExtension K) Δ} (hx : x ∈ Band (magneticExtension K) Δ p) :
    Eigen (magneticExtension K) Δ 0 x := by
  have hc := magneticExtension_conformal hν hS h
  have hb := boundedOrbit hν hS h
    (fun m l x _ => congrFun (magneticExtension_spin K m l) x) hc
  refine fixed_of_orthogonal hν hS h (band_mono hp.le hx) ?_
  intro i
  have ht : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hh := (ht.rpow_const (p := Δ-p) (Or.inr (sub_nonneg.mpr hp.le))).const_mul
    (‖x‖ * ‖state K Δ i‖)
  rw [Real.zero_rpow (sub_pos.mpr hp).ne',mul_zero] at hh
  refine abs_nonpos_iff.mp (ge_of_tendsto hh ?_)
  filter_upwards [Layer.eventually_unit] with t h₀
  refine (band_estimate hc hb hx h₀ (state K Δ i)).trans_eq ?_
  rw [eigen hν hS h i t h₀,norm_smul_of_nonneg (Real.rpow_pos_of_pos h₀.1 Δ).le,
    sub_eq_add_neg,Real.rpow_add h₀.1]
  ring

end Magnet

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd
end
