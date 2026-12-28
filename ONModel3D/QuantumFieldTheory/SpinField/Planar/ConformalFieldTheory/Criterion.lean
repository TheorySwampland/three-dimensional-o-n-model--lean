module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Assembly

/-! Equivalent probe and separated-kernel criteria for the joint limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory

open Critical Critical.Interaction NonGaussian Scaling Scaling.Collision
open Scaling.FirstZero Scaling.FirstZero.Ball MeasureTheory Filter
open QFTInfra.Field.CorrelationFunction
open scoped Topology

variable {ν : State} {S : LatticeFamily} {Δ : ℝ}

/-- The probe is fixed only for the uniqueness test. The inversion
patch may be observed in any competing unit on any one subsequence. -/
theorem criterion (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (p : RealTest) (hp : p ≠ 0) :
    (∃ (z : Spacing → Spacing) (μ : FieldLaw 2) (M : MomentFamily 2)
      (W : JointDistribution 2 (Fin 2)) (K : Kernel 2) (d : ℝ),
      IsConformalScalingLimit ν S z μ M W K d ∧ ClassifiesScalingLimits ν S z μ W d) ↔
      (∃ η, clusterLaws ν S p = {η}) ∧ HasPatch ν S := by
  constructor
  · rintro ⟨z, μ, M, W, K, d, h, _⟩
    exact ⟨probe_from_conformal hν hS h p hp, μ, d, competitor h.convergence.1 h.nondegenerate,
      h.dilation, Patch.of_conformal h.reconstruction.1 h.separated h.primary⟩
  · rintro ⟨hu, hc⟩
    exact of_full_limit hν hS ((probe_iff hν hS p hp).mpr hu) hc

/-- The first-zero formulation already determines the full classification
at the same dimension, including joint moments and the strict endpoint. -/
theorem first_zero_iff (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) :
    HasConformalLimit ν S Δ ↔
      ∃ (z : Spacing → Spacing) (μ : FieldLaw 2) (M : MomentFamily 2)
        (W : JointDistribution 2 (Fin 2)) (K : Kernel 2),
        IsConformalScalingLimit ν S z μ M W K Δ ∧ ClassifiesScalingLimits ν S z μ W Δ := by
  constructor
  · rintro ⟨_, _, z, μ, M, W, K, hl, hn, _, _, _, hr, _, hd, _, hk, _, hc, _, _, hu⟩
    have hf : HasFullLimit ν S := ⟨z, μ, hl.1, law_ne_zero hn⟩
    have hp : HasPatch ν S :=
      ⟨μ, Δ, competitor hl.1 hn, hd, Patch.of_conformal hr.1 hk hc⟩
    obtain ⟨w, η, T, V, L, d, h, u⟩ := of_full_limit hν hS hf hp
    have he := (hu η (competitor h.convergence.1 h.nondegenerate) d).mp h.dilation
    exact he ▸ ⟨w, η, T, V, L, h, u⟩
  · rintro ⟨z, μ, M, W, K, h, u⟩
    exact h.has_conformal_limit u

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory
