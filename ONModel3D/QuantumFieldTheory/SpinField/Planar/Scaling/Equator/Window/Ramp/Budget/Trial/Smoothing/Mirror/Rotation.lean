module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Rotation.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Scale.Definition
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State

/-! Two prescribed interior angle tables with their common
signs forgotten. The cost of rotating either table is the product
of the second harmonics to the two surrounding walls. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Rotation

open MeasureTheory StatisticalMechanics PhaseDiagram LayerBridge.Twist
open Stress.Fixed.Construction.WallGate (region induced)
open NonGaussian (betaChi)
open Affinity (spin)
open Relay

variable {S T D E Λ : Finset Site}

theorem bound : Scale.RotationBound := by
  intro S T D E Λ hs ht hD hE hd _ hg hu o a b z
  let μ := XY.freeLaw betaChi Λ
  let W := induced betaChi o Λ
  have hw : Continuous W := continuous_graphWeight _ _ _
  have hz : 0 < ∫ v, W v ∂XY.product ↥Λ := total_pos hw (graphWeight_pos _ _ _)
  have h : S ⊆ Λ := hs.trans ((subset_neighborhood D).trans hD)
  have k : T ⊆ Λ := ht.trans ((subset_neighborhood E).trans hE)
  let F := side h D a
  let G := side k E b
  have hp := joint_price hs ht hD hE hd h k o a b
  have hi (u v : Circle) : price μ F G u v = price μ F G 1 (v / u) := by
    rw [hp, hp, div_one]
  have hc : Continuous (price μ F G 1) := by
    have he : price μ F G 1 =
        fun u => Affinity.even (region Λ S) (region Λ T) W a (spin u b) /
          (∫ v, W v ∂XY.product ↥Λ) := by
      funext u
      exact (hp 1 u).trans (by rw [div_one])
    rw [he]
    have hb : Continuous (fun u => spin u b) :=
      continuous_pi fun i => continuous_id.mul continuous_const
    have hj := continuous_joint (region Λ S) (region Λ T) hw a
    simp only [Affinity.even_eq]
    exact (((hj.comp hb).add (hj.comp hb.neg)).div_const _).div_const _
  have hf : harmonic betaChi μ D S 1 ≤ 1/8 := by rwa [harmonic_tau μ hs]
  have hj : harmonic betaChi μ E T 1 ≤ 1/8 := by rwa [harmonic_tau μ ht]
  have he := pair (side_oscillates h hs a hf) (side_oscillates k ht b hj) hc hi z
  rw [hp, hp, div_one, div_one, spin_one, harmonic_tau μ hs, harmonic_tau μ ht,
    ← mul_div_assoc] at he
  exact (div_le_div_iff_of_pos_right hz).mp he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Rotation
end
