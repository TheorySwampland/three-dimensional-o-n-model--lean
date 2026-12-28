module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Collar.Deletion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.ErrorMoment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.Twist
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Main
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Trace

/-! The true exterior can be sampled in any larger free volume or
in the full lattice. A single deletion comparison transfers every
fixed even moment from the same local reference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Collar

open MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open NonGaussian.Threshold (axial axial_pos betaChi_pos)
open NonGaussian.Qualification (amplitude amplitude_pos)
open Plan.Scale

variable {ν μ η : State} {o : Site} {α C K N h x A B H : ℝ} {l d q r p : ℕ}
open PhaseDiagram
open Stress.Fixed.Construction.WallGate (cost_inner)

variable {M : ℝ} {V : Finset Site}

def localLaw (o : Site) (d : ℕ) := XY.freeLaw betaChi (move o (box (128 * d)))

theorem Dominates.weaken (h : Dominates η μ V M) {M' : ℝ} (hm : M ≤ M') :
    Dominates η μ V M' :=
  fun F hf hp hl => (h F hf hp hl).trans
    (mul_le_mul_of_nonneg_right hm (integral_nonneg hp))

theorem Dominates.power (h : Dominates η μ V M) (hm : 1 ≤ M) (hp : Even p) (hp' : p ≠ 0)
    {F : SpinConfiguration 2 → ℝ} (hf : Continuous F) (hl : DependsOn F (V : Set Site))
    (he : (∫ σ, F σ ^ p ∂μ.toMeasure) ≤ A ^ p) :
    (∫ σ, F σ ^ p ∂η.toMeasure) ≤ (M * A) ^ p := by
  have hM : M ≤ M ^ p := by
    simpa only [pow_one] using pow_le_pow_right₀ hm (Nat.one_le_iff_ne_zero.mpr hp')
  rw [mul_pow]
  exact (h (fun σ => F σ ^ p) (hf.pow p) (fun _ => hp.pow_nonneg _)
    (fun _ _ hh => congrArg (· ^ p) (hl hh))).trans (mul_le_mul hM he
      (integral_nonneg (fun _ => hp.pow_nonneg _)) (hp.pow_nonneg _))

theorem local_domination (ht : Current.BoundedTwist) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (η : State) (o : Site) (d : ℕ), 1 ≤ d →
      FreeExterior η (move o (box (128 * d))) →
        Dominates η (localLaw o d) (move o (box (32 * d))) M := by
  obtain ⟨M, hM, hc⟩ := cost_inner ht
  refine ⟨max 1 M, le_max_left _ _, fun η o d hd he => ?_⟩
  have hr : 2 ≤ 32 * d := by omega
  rw [show 128 * d = 4 * (32 * d) by omega] at he
  have hu := dominates_box (show 1 ≤ 32 * d by omega) hM (hc _ hr) he
  rw [show 4 * (32 * d) = 128 * d by omega] at hu
  exact hu.weaken (le_max_right 1 M)

theorem local_transfer (h : Dominates η μ (move o (box (32 * d))) M) (hm : 1 ≤ M)
    (hl : 1 ≤ l) (hd : l ≤ d) (hp : Even p) (hp' : p ≠ 0)
    (he : (∫ σ, error betaChi μ (move o (box d)) (move o (box l))
      (signal betaChi μ (move o (box d)) (move o (box l))) σ ^ p ∂μ.toMeasure) ≤ A ^ p) :
    (∫ σ, error betaChi μ (move o (box d)) (move o (box l))
      (signal betaChi μ (move o (box d)) (move o (box l))) σ ^ p ∂η.toMeasure) ≤ (M * A) ^ p := by
  have hs : neighborhood (move o (box d)) ⊆ move o (box (32 * d)) :=
    (Prediction.surround o d).trans (cube_inside o (by omega))
  exact h.power hm hp hp' (continuous_error _ _ _ _ (continuous_signal _ _ _ _))
    (fun _ _ hh => error_on_boundary _ _ (cube_inside o hd)
      (fun i hi => hh i (hs (Finset.mem_sdiff.mp hi).1))) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Collar
end
