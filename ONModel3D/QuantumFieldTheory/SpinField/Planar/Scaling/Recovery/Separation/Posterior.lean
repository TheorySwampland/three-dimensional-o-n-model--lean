module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Error
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer.Given
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Cell.Local

/-! # Passage to the free state for a finite observation -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation

open MeasureTheory Filter
open Critical Scaling NonGaussian QFTInfra.Foundation
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {a : ℕ → Spacing} {μ : FieldLaw 2}

open StatisticalMechanics PhaseDiagram
open NonGaussian.Threshold (betaChi_pos)
open Cell (information information_eq)
local notation "Ω" => SpinConfiguration 2

open Stiffness.Markov (Resampled slice posterior given_eq_posterior continuous_posterior
  fieldKernel fieldKernel_pos fieldKernel_resampled)
open Current.Lattice.Layer (freeLaw_eq)

theorem error_posterior {T : Finset Site} {κ : C(Ω × Pattern 2 T,ℝ)}
    (hκ : ∀ p, 0 < κ p) (hν : Resampled κ ν) (F G : C(Ω,ℝ)) :
    error ν.toMeasure (information (T : Set Site)) F G =
      ∫ σ, |posterior κ (F*G) ν σ - posterior κ F ν σ * posterior κ G ν σ|
        ∂ν.toMeasure := by
  rw [information_eq]
  exact error_eq (given_eq_posterior hκ hν F) (given_eq_posterior hκ hν G)
    (given_eq_posterior hκ hν (F*G))

theorem tendsto_region (hν : IsFreeBoundaryState betaChi ν) (T : Finset Site)
    (F G : C(Ω,ℝ)) :
    Tendsto (fun Λ => error (XY.freeLaw betaChi Λ).toMeasure (information (T : Set Site)) F G)
      atTop (𝓝 (error ν.toMeasure (information (T : Set Site)) F G)) := by
  have hl : Tendsto (XY.freeLaw betaChi) atTop (𝓝 ν) := by
    rw [free_unique hν Threshold.free_at_chi]
    exact XY.tendsto_freeLaw betaChi_pos.le («Ω» := id) fun S => eventually_ge_atTop S
  let κ := fieldKernel betaChi XY.axis T
  have hk : ∀ p, 0 < κ p := fieldKernel_pos betaChi XY.axis T
  let H : C((ℝ × ProbabilityMeasure Ω) × Ω,ℝ) :=
    ⟨fun p => |posterior (slice κ p.1.1) (F*G) p.1.2 p.2 -
      posterior (slice κ p.1.1) F p.1.2 p.2 * posterior (slice κ p.1.1) G p.1.2 p.2|,
      ((continuous_posterior κ hk (F*G)).sub
        ((continuous_posterior κ hk F).mul (continuous_posterior κ hk G))).abs⟩
  have hp : ∀ p, 0 < slice κ 0 p := fun p => hk (0,p)
  have hr : Resampled (slice κ 0) ν :=
    fieldKernel_resampled fun H => ExternalField.isFieldGibbs_iff.mp
      (ExternalField.isFieldGibbs_zero.mpr (Threshold.state_of_free hν).gibbs) T H
  rw [error_posterior hp hr]
  have ht := tendsto_integral_joint ((tendsto_const_nhds (x := (0:ℝ))).prodMk_nhds hl) hl H
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop (neighborhood T)] with Λ hΛ
  refine (error_posterior hp (ν := XY.freeLaw betaChi Λ) ?_ F G).symm
  refine fieldKernel_resampled fun H => ?_
  rw [← freeLaw_eq]
  exact ExternalField.integral_fieldResample_volume betaChi XY.axis 0 hΛ 0 _ H

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation
end
