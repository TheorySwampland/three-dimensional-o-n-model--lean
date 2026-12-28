module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.FirstBand
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Volume.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Gap

/-!
# Radial estimates after the first band

Removing just the vacuum costs one magnetic power. The cylinder
twist bound makes an upper band finite-dimensional and opens an
interval immediately above the magnetic energy. After removing both
magnetic states as well, the flow gains a strictly larger power.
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

namespace Vacuum

variable {G : ScalarStressKernel 2 (Fin 2)} {s p : ℝ}

private theorem remainder_norm {x y : Space G Δ} (h : ⟪x-y,y⟫_ℝ = 0) : ‖x-y‖ ≤ ‖x‖ := by
  by_cases he : x - y = 0
  · rw [he,norm_zero]
    exact norm_nonneg _
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr he)
  rw [← sq,← real_inner_self_eq_norm_sq,inner_sub_right,h,sub_zero]
  exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)

theorem vacuum_decay (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hs : UnitRadius s)
    (x : Space (magneticExtension K) Δ) :
    ‖flow (magneticExtension K) Δ s x - ⟪x,unit K Δ⟫_ℝ • unit K Δ‖ ≤ s ^ Δ * ‖x‖ := by
  have hc := magneticExtension_conformal hν hS h
  have hb := boundedOrbit hν hS h
    (fun m l x _ => congrFun (magneticExtension_spin K m l) x) hc
  let y := ⟪x,unit K Δ⟫_ℝ • unit K Δ
  have he : ⟪x-y,unit K Δ⟫_ℝ = 0 := by
    dsimp only [y]
    rw [inner_sub_left,real_inner_smul_left,self hν hS h,mul_one,sub_self]
  have hn : ‖x-y‖ ≤ ‖x‖ :=
    remainder_norm (by rw [show ⟪x-y,y⟫_ℝ = ⟪x,unit K Δ⟫_ℝ * ⟪x-y,unit K Δ⟫_ℝ from
      real_inner_smul_right _ _ _, he,mul_zero])
  have hl : Tendsto (fun p : ℝ => s^p * ‖x‖) (𝓝[<] Δ) (𝓝 (s^Δ * ‖x‖)) :=
    (continuous_const.rpow continuous_id (fun _ => Or.inl hs.1.ne') |>.continuousWithinAt
      (x := Δ) (s := Set.Iio Δ) |>.tendsto).mul_const _
  refine ge_of_tendsto hl ?_
  filter_upwards [Ioo_mem_nhdsLT (by linarith only [h.lower] : 0 < Δ)] with p hp
  have hy : x-y ∈ (Band (magneticExtension K) Δ p)ᗮ := by
    refine (Submodule.mem_orthogonal' _ _).mpr fun u hu => ?_
    rw [below hν hS h hp.2 hu, real_inner_smul_right,he,mul_zero]
  have hm := Multiple.Expansion.orthogonal_decay hc hb hp.1.le hs hy
  rw [map_sub,show flow (magneticExtension K) Δ s y = y by
    dsimp only [y]
    rw [map_smul,fixed hν hS h s hs,Real.rpow_zero,one_smul]] at hm
  exact hm.trans (mul_le_mul_of_nonneg_left hn (Real.rpow_pos_of_pos hs.1 _).le)

def first (K : Kernel 2) (Δ : ℝ) (x : Space (magneticExtension K) Δ) :=
  ⟪x,unit K Δ⟫_ℝ • unit K Δ + Magnet.projection K Δ x

theorem first_mem (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (x : Space (magneticExtension K) Δ) :
    first K Δ x ∈ Band (magneticExtension K) Δ Δ := by
  have hp : Eigen (magneticExtension K) Δ Δ (Magnet.projection K Δ x) := Magnet.projection_mem hν hS h x
  exact Submodule.add_mem _ (Submodule.smul_mem _ _
    (band_mono (by linarith only [h.lower] : 0 ≤ Δ) (fixed hν hS h).band)) hp.band

theorem first_residual (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (x : Space (magneticExtension K) Δ) :
    x - first K Δ x ∈ (Band (magneticExtension K) Δ Δ)ᗮ := by
  have hz (i) : ⟪unit K Δ,Magnet.state K Δ i⟫_ℝ = 0 :=
    (real_inner_comm ..).trans (magnet_zero hν hS h i)
  have ha : ⟪x - first K Δ x,unit K Δ⟫_ℝ = 0 := by
    simp only [first,inner_sub_left,inner_add_left,Magnet.projection,sum_inner,
      real_inner_smul_left,self hν hS h,magnet_zero hν hS h,mul_one,mul_zero,
      Finset.sum_const_zero,add_zero,sub_self]
  have hb (i) : ⟪x - first K Δ x,Magnet.state K Δ i⟫_ℝ = 0 := by
    rw [first,inner_sub_left,inner_add_left,real_inner_smul_left,hz,mul_zero,zero_add,
      Magnet.projection_inner hν hS h,sub_self]
  refine (Submodule.mem_orthogonal' _ _).mpr fun y hy => ?_
  rw [decompose hν hS h hy]
  simp only [inner_add_right,Magnet.projection,inner_sum,real_inner_smul_right,ha,hb,
    mul_zero,Finset.sum_const_zero,add_zero]

theorem first_decay (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist) :
    ∃ q : ℝ, Δ < q ∧ ∀ s : ℝ, UnitRadius s → ∀ x : Space (magneticExtension K) Δ,
      ‖flow (magneticExtension K) Δ s x - (⟪x,unit K Δ⟫_ℝ • unit K Δ +
        s^Δ • Magnet.projection K Δ x)‖ ≤ s^q * ‖x‖ := by
  have hc := magneticExtension_conformal hν hS h
  have hb := boundedOrbit hν hS h
    (fun m l x _ => congrFun (magneticExtension_spin K m l) x) hc
  obtain ⟨q,hq,_,he⟩ := band_gap hc hb (by linarith : Δ < Δ+1)
    (Fixed.Construction.Visible.Volume.finite hν hS h ht (Δ+1))
  refine ⟨q,hq,fun s hs x => ?_⟩
  have hr := first_residual hν hS h x
  have hn := remainder_norm ((Submodule.mem_orthogonal' _ _).mp hr _ (first_mem hν hS h x))
  rw [← he] at hr
  have hm := Multiple.Expansion.orthogonal_decay hc hb (by linarith only [h.lower,hq]) hs hr
  have hp : Eigen (magneticExtension K) Δ Δ (Magnet.projection K Δ x) := Magnet.projection_mem hν hS h x
  rw [map_sub,first,map_add,map_smul,fixed hν hS h s hs,Real.rpow_zero,one_smul,hp s hs] at hm
  exact hm.trans (mul_le_mul_of_nonneg_left hn (Real.rpow_pos_of_pos hs.1 _).le)

end Vacuum

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd
end
