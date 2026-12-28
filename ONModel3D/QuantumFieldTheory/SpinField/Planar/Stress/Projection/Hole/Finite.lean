module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Hole.Harmonic
import ONModel3D.StatisticalMechanics.FiniteVolume
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State

/-!
# The finite-volume angle partition and its normalized correlation

The zero-field partition cancels between the zeroth and first harmonics.
Consequently the angular ratio is a continuous statistic of the spin law.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Hole

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian Filter MeasureTheory
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {A B D Ω : Finset Site}
    {s r : ℕ} {x y : Site} {C t : ℝ}

theorem joint_eq (t : ℝ) (D B A : Finset Site) (u : Circle) :
    joint t D B A u = moment (XY.freeLaw betaChi D) t B A u *
      ∫ η, ONModel3D.weight betaChi D 0 η ∂reference 2 D := by
  let H : C(SpinConfiguration 2, ℝ) :=
    ⟨fun σ => soft t B 1 σ * soft t A u σ, (soft_continuous _ _ _).mul (soft_continuous _ _ _)⟩
  change _ = (∫ σ, H σ ∂(volumeLaw betaChi D 0 XY.aligned).toMeasure) * _
  rw [integral_volumeLaw, finiteExpectation,
    div_mul_cancel₀ _ (StatisticalMechanics.partition_pos (N := 2) betaChi D 0).ne']
  exact integral_congr_ae (.of_forall fun _ => mul_comm _ _)

theorem joint_continuous (t : ℝ) (D B A : Finset Site) :
    Continuous (joint t D B A) := by
  simp_rw [show joint t D B A = _ from funext (joint_eq t D B A)]
  exact (moment_continuous _ _ _ _).mul continuous_const

theorem integral_joint_pos (t : ℝ) (D B A : Finset Site) :
    0 < ∫ u, joint t D B A u ∂XY.uniform := by
  simp_rw [joint_eq]
  rw [integral_mul_const]
  exact mul_pos (integral_moment_pos _ _ _ _) (StatisticalMechanics.partition_pos _ _ _)

theorem ghost_eq (t : ℝ) (D B A : Finset Site) :
    ghost (XY.freeLaw betaChi D) t B A =
      (∫ u, XY.re u * joint t D B A u ∂XY.uniform) / ∫ u, joint t D B A u ∂XY.uniform := by
  simp only [joint_eq, ← mul_assoc, integral_mul_const]
  exact (mul_div_mul_right _ _ (StatisticalMechanics.partition_pos _ _ _).ne').symm

theorem tendsto_ghost (hν : IsFreeBoundaryState betaChi ν) (t : ℝ) (B A : Finset Site) :
    Tendsto (fun m => ghost (XY.freeLaw betaChi (box m)) t B A) atTop
      (𝓝 (ghost ν t B A)) := by
  rw [free_unique hν NonGaussian.Threshold.free_at_chi]
  exact (continuous_ghost t B A).continuousAt.tendsto.comp
    (XY.tendsto_freeLaw NonGaussian.Threshold.betaChi_pos.le eventually_subset_box)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Hole
end
