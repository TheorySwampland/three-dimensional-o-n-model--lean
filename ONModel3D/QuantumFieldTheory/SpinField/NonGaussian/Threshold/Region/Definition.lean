module

public import ONModel3D.Definition
import Mathlib.Tactic.Linarith

/-! Positive-axis windows for the arm comparisons in ratio/arm.md (3)–(4).
The inner window lies in the shell from one eighth to one quarter
of the radius, as in embedding/association/peak.md. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Region

def InCone (θ : ℝ) (u : ℕ) (z : Site) : Prop :=
  (u : ℝ) / 6 ≤ (z 0 : ℝ) ∧ (z 0 : ℝ) ≤ (u : ℝ) / 5 ∧
    ‖z - Pi.single 0 (z 0)‖ ≤ θ * u

def InOuter (θ : ℝ) (v : ℕ) (x : Site) : Prop :=
  (v : ℝ) ≤ (x 0 : ℝ) ∧ (x 0 : ℝ) ≤ (3 / 2 : ℝ) * v ∧
    ‖x - Pi.single 0 (x 0)‖ ≤ θ * v

variable {θ : ℝ} {u v : ℕ} {x z : Site}

private theorem first_le_norm (x : Site) : (x 0 : ℝ) ≤ ‖x‖ := by
  have h := norm_le_pi_norm x 0
  rw [Int.norm_eq_abs] at h
  exact (le_abs_self _).trans h

private theorem norm_le (h : 0 ≤ (x 0 : ℝ)) :
    ‖x‖ ≤ ‖x - Pi.single 0 (x 0)‖ + (x 0 : ℝ) := by
  simpa only [Pi.norm_single,Int.norm_eq_abs,abs_of_nonneg h] using
    norm_le_norm_sub_add x (Pi.single 0 (x 0))

theorem InCone.norm_lower (h : InCone θ u z) : (u : ℝ) / 8 ≤ ‖z‖ := by
  linarith only [Nat.cast_nonneg (α := ℝ) u,h.1,first_le_norm z]

theorem InCone.norm_upper (h : InCone θ u z) (hθ : θ ≤ 1 / 100) :
    ‖z‖ ≤ (u : ℝ) / 4 := by
  have hu : 0 ≤ (u : ℝ) := Nat.cast_nonneg _
  have h0 : 0 ≤ (z 0 : ℝ) := (div_nonneg hu (by norm_num)).trans h.1
  linarith only [norm_le h0,h.2.1,h.2.2,mul_le_mul_of_nonneg_right hθ hu,hu]

theorem InOuter.norm_lower (h : InOuter θ v x) : (v : ℝ) ≤ ‖x‖ :=
  h.1.trans (first_le_norm x)

theorem InOuter.norm_upper (h : InOuter θ v x) (hθ : θ ≤ 1 / 100) :
    ‖x‖ ≤ 2 * (v : ℝ) := by
  have hv : 0 ≤ (v : ℝ) := Nat.cast_nonneg _
  linarith only [norm_le (hv.trans h.1),h.2.1,h.2.2,mul_le_mul_of_nonneg_right hθ hv,hv]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Region
