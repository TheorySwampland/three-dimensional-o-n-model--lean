module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Uncolored.Tail.Pinning
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Tail.Pin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Pin
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Conditional terminal loss after a cluster exploration

At arbitrary fixed amplitudes and signs outside the unresolved sites,
the expected terminal loss is at most twice the cross response of the
retained graph. A positive continuous decreasing factor accounts for
the closed edges incident to earlier clusters.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Uncolored.Tail

open Critical.AxialComparison Construction.WallGate.Angle MeasureTheory
open scoped unitInterval

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {x y : E → V} {J K : E → ℝ} {M S T : Finset V} {C : ℝ}

theorem loss_profile (x y : E → V) (K : E → ℝ) (M T : Finset V) (u : V → I) :
    loss x y K M T (put M 1 u) * profile x y K K M 1 (fun _ => false) u =
      profile x y K K M 1 (fun _ => false) u -
        profile x y K K M 1 (fun i => decide (i ∈ T)) u := by
  simp only [loss, profile, sub_mul, one_mul]
  rw [mul_left_comm, div_mul_cancel₀ _ (pinZ_pos _ _ _ _ _ _).ne']

theorem aligned_loss_le (hk : 0 ≤ K)
    (hms : Disjoint M S) (hmt : Disjoint M T) (hst : Disjoint S T)
    (he : ∀ e, K e ≠ 0 → x e ∈ M ∪ S ∪ T ∧ y e ∈ M ∪ S ∪ T)
    (hc : ∀ t : ℝ, 0 < t → cross x y K (pinField S t) (pinField T t) ≤ C) :
    let P := profile x y K K M 1 (fun _ => false)
    (∫ u, loss x y K M T (put M 1 u) * P u ∂Measure.pi fun _ => amplitudePrior) ≤
      2 * C * ∫ u, P u ∂Measure.pi fun _ => amplitudePrior := by
  dsimp only
  simp only [loss_profile]
  rw [integral_sub
    ((continuous_profile _ _ _ _ _ _ _).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((continuous_profile _ _ _ _ _ _ _).integrable_of_hasCompactSupport (.of_compactSpace _)),
    profile_joint_aligned hms hmt he, profile_joint_opposite hms hmt hst he, ← mul_sub,
    mul_left_comm (2 * C)]
  exact mul_le_mul_of_nonneg_left (Arm.pin_loss hk hst hc) (signCount_pos V).le

theorem integral_loss_le (hk : 0 ≤ K) (hkj : K ≤ J)
    (hms : Disjoint M S) (hmt : Disjoint M T) (hst : Disjoint S T)
    (he : ∀ e, K e ≠ 0 → x e ∈ M ∪ S ∪ T ∧ y e ∈ M ∪ S ∪ T)
    (hc : ∀ t : ℝ, 0 < t → cross x y K (pinField S t) (pinField T t) ≤ C)
    (b : V → I) (τ : V → Bool) {w : (V → I) → ℝ}
    (hw : Continuous w) (hp : ∀ u, 0 < w u) (hm : Antitone w) :
    let Q := fun u => signPartition x y J (otherBlock (put M b u)) *
      pinZ x y K M (put M b u) τ * w u
    (∫ u, loss x y K M T (put M b u) * Q u ∂Measure.pi fun _ => amplitudePrior) ≤
      2 * C * ∫ u, Q u ∂Measure.pi fun _ => amplitudePrior :=
  compare_profile x y M hk hkj b τ hw hp hm (continuous_loss x y K M T)
    (monotone_loss x y M hk T) (aligned_loss_le hk hms hmt hst he hc)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Uncolored.Tail
end
