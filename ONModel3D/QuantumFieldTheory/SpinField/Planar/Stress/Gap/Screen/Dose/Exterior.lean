module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Dose.Embed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Arm.Positive
import ONModel3D.StatisticalMechanics.ExternalField.Kernel.Cancel

/-!
# Exterior fields of arbitrary strength

Enlarge the graph until the chosen box is interior. Resampling
there leaves the exponential of the exterior field unchanged.
The aligned boundary comparison applies to the remaining spin.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Dose

open Construction Construction.WallGate StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge NonGaussian MeasureTheory Filter
open scoped Topology

variable {Ω : Finset Site}

open LayerBridge.Twist (graphWeight)
open Scaling.Thermal.Dose (arm)
open NonGaussian.Threshold (betaChi_pos)

variable {D : Finset Site} {L : ↥(incidentBonds Ω) → ℝ} {H : Site → ℝ}

theorem tilt_exterior (h : ∀ x ∈ D, H x = 0) (σ : SpinConfiguration 2) (η : Pattern 2 D) :
    tilt Ω H (fillRegion D σ η) = tilt Ω H σ := by
  refine congrArg Real.exp (Finset.sum_congr rfl fun x _ => ?_)
  by_cases hx : x ∈ D
  · rw [h x hx, zero_mul, zero_mul]
  simp [coord, fillRegion, hx]

theorem m_interior (o : ↥Ω) (h : neighborhood D ⊆ Ω)
    (hz : ∀ x ∈ D, H x = 0) (i : ↥Ω) (hi : i.val ∈ D) :
    m (induced betaChi o Ω) (clip Ω H) i ≤ arm betaChi D i.val := by
  let ν : ProbabilityMeasure (SpinConfiguration 2) := volumeLaw betaChi Ω 0 (exterior 0)
  let F := coord i.val
  let G := tilt Ω H
  have hp : 0 < ∫ σ, G σ ∂ν.toMeasure :=
    integral_exp_pos (G.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
  have hu (σ : SpinConfiguration 2) : resample betaChi D F σ ≤ arm betaChi D i.val := by
    rw [← integral_updateLaw]
    exact (le_abs_self _).trans (Shell.Arm.single hi 0 σ)
  rw [m_induced _ _ (Finset.Subset.refl Ω) _ _ i.property, div_le_iff₀ hp,
    ← integral_const_mul, integral_resample_of_interior betaChi h 0 (exterior 0) (F * G)]
  refine integral_mono
    ((continuous_resample betaChi D (F * G)).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((continuous_const.mul G.continuous).integrable_of_hasCompactSupport (.of_compactSpace _))
    fun σ => ?_
  rw [ExternalField.resample_mul_exterior _ _ _ _ (tilt_exterior hz)]
  exact mul_le_mul_of_nonneg_right (hu σ) (Real.exp_pos _).le

theorem m_exterior (o : ↥Ω) (hL : 0 ≤ L) (hle : L ≤ XY.freeCoupling betaChi Ω Ω)
    (hH : 0 ≤ H) (hz : ∀ x ∈ D, H x = 0) (i : ↥Ω) (hi : i.val ∈ D) :
    m (graphWeight (first o) (last o) L) H i ≤ arm betaChi D i.val := by
  let V := Ω ∪ neighborhood D
  have hv : Ω ⊆ V := Finset.subset_union_left
  let a : ↥V := ⟨i.val, hv i.property⟩
  have h₀ : 0 ≤ clip Ω H := fun x => ite_nonneg (hH x) le_rfl
  have h₁ : clip Ω H ≤ clip V (clip Ω H) := by
    intro x
    by_cases hx : x ∈ V
    · exact (ite_eq_left hx).ge
    have hy : x ∉ Ω := fun h => hx (hv h)
    simp [clip, hx, hy]
  have h₂ : ∀ x ∈ D, clip Ω H x = 0 := fun x hx => by simp [clip, hz x hx]
  refine (m_mono _ _ hL hle hH le_rfl i).trans ?_
  change m (induced betaChi o Ω) H i ≤ _
  rw [m_extend betaChi a hv H o i]
  refine le_trans ?_ (m_interior a Finset.subset_union_right h₂ a hi)
  exact m_mono (first a) (last a) (XY.freeCoupling_nonneg betaChi_pos.le Ω V)
    (XY.freeCoupling_le betaChi_pos.le le_rfl hv) h₀ h₁ a

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Dose
end
