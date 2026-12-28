module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Probe

/-! # A uniform shear bound on compact families of separated spectators -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

open Critical Scaling NonGaussian Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ} {m : ℕ}

namespace Silent

open Insertion.Radial

/-- The limiting stress reading satisfies a Cauchy estimate with the
same scalar shear infimum for all tensors and all magnetic labels. -/
theorem single_square_le (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (A : Tensor) (B : ℝ) (l : Fin m → Fin 2)
    {L : Set (Point 2 × Config 2 m)} (hL : IsCompact L)
    (hd : ∀ p ∈ L, Function.Injective (Fin.cons p.1 p.2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ L, Shear.single K Δ B A l p ^ 2 ≤
      C * sInf (shearSquare (K 4) Δ '' Set.Ioo 0 1) := by
  have hc := magneticExtension_conformal hν hS h
  have hm (v : Fin 4 → Fin 2) (x : Config 2 4) (_ : Function.Injective x) :
      magneticExtension K 4 (.inl ∘ v) x = K 4 v x :=
    congrFun (magneticExtension_spin K 4 v) x
  obtain ⟨r,hr,he⟩ := chart_size hL hd
  obtain ⟨D,hD⟩ := compact_majorant hc hL hr hd he l
  let C := (r⁻¹ ^ (-(m:ℝ)*Δ - 3))^2 * (Shear.faceConstant Δ B A ^ 2 * 2) * |D|
  refine ⟨C,by unfold C; positivity,?_⟩
  intro p hp
  have ht := Shear.tendsto_single hν hS h (Shear.square_subpower hν hS h) A B l (p := p) (hd p hp)
  have hu := ((Shear.square_tendsto hν hS h).comp (tendsto_width hr)).const_mul C
  refine le_of_tendsto_of_tendsto (ht.pow 2) hu ?_
  filter_upwards [self_mem_nhdsWithin,narrow_width hr] with t ht' hw
  have hi := (Fin.cons_injective_iff.mp (hd p hp)).2
  have hrt := mul_pos hr (show 0 < t from ht')
  have hb := split_sq_le hc hrt hw A B l (magnify_injective hr hi) (he p hp)
  have hx := hD p hp
  rw [Real.norm_eq_abs] at hx
  have hv := (le_abs_self _).trans (hx.trans (le_abs_self D))
  have hf := mul_le_mul_of_nonneg_left hv (Shear.profile_nonneg hc A B hrt hw)
  have hg := mul_le_mul_of_nonneg_right (Shear.profile_le hc hm hrt hw A B) (abs_nonneg D)
  dsimp only [Function.comp_apply]
  rw [normalized_split hc hr ht' hw A B l p hi (he p hp),mul_pow]
  refine (mul_le_mul_of_nonneg_left (hb.trans (hf.trans hg)) (sq_nonneg _)).trans_eq ?_
  unfold C
  ring

end Silent

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
