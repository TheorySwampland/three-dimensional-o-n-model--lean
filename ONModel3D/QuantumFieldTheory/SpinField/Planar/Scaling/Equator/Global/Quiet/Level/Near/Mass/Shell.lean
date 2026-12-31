module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Seam.Value
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Inverse-square shell majorants give a common radial measure for
both the smoothing error at the pole and the thin annulus at the
equator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Mass

open Critical Critical.Interaction Filter Real Set MeasureTheory
open Split (inside face flux)
open QFTInfra.Foundation (Point)
open Seam (Uniform Modulus)
open Mean (profile)
open scoped Topology

variable {a b d K T s ε κ c r t B E E₁ E₂ p : ℝ} {f : ℝ → ℝ} {x y : Point 2}

def shell (a b : ℝ) := (Ioc a b).indicator (fun r => 1/r^2)
def weight (a b : ℝ) (x : Point 2) := shell a b (radius x)

theorem shell_nonneg (a b r : ℝ) : 0 ≤ shell a b r :=
  indicator_nonneg (fun _ _ => by positivity) _

theorem weight_nonneg (a b : ℝ) (x : Point 2) : 0 ≤ weight a b x := shell_nonneg _ _ _

theorem weighted (ha : 0 ≤ a) (b : ℝ) :
    (fun r => r^2 * shell a b r) = (Ioc a b).indicator (fun _ => (1:ℝ)) := by
  funext r
  by_cases hr : r ∈ Ioc a b
  · have hp := ha.trans_lt hr.1
    rw [shell,indicator_of_mem hr,indicator_of_mem hr]
    field_simp
  rw [shell,indicator_of_notMem hr,indicator_of_notMem hr,mul_zero]

theorem integrable (ha : 0 ≤ a) (b : ℝ) : Integrable (weight a b) := by
  unfold weight
  rw [Slice.volume_integrable,weighted ha]
  apply Integrable.integrableOn
  rw [integrable_indicator_iff measurableSet_Ioc]
  exact integrableOn_const (by simp)

theorem mass (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ x, weight a b x) = 4*π*(b-a) := by
  have he : Ioc a b ⊆ Ioi 0 := fun _ hr => ha.trans_lt hr.1
  simp only [weight]
  rw [Slice.volume_formula,weighted ha,setIntegral_indicator measurableSet_Ioc,
    inter_eq_self_of_subset_right he,setIntegral_const,Real.volume_real_Ioc_of_le hab,smul_eq_mul,
    mul_one]

theorem shell_cost (ha : 0 ≤ a) (hr : r ∈ Ioc a b) (hB : 0 ≤ B) {v : ℝ}
    (hv : |v| ≤ B) (hT : 0 ≤ T) :
    |T*v/r| ≤ b*T*B * shell a b r := by
  have hp := ha.trans_lt hr.1
  rw [abs_div,abs_mul,abs_of_nonneg hT,abs_of_pos hp,shell,indicator_of_mem hr,
    ← mul_div_assoc,mul_one,div_le_div_iff₀ hp (by positivity)]
  calc
    _ ≤ T*B*r^2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv hT) (by positivity)
    _ = r*T*B*r := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hr.2 hT) hB) hp.le

theorem disk_cost (hr : 0 ≤ r) (hB : 0 ≤ B) {v : ℝ} (hv : |v| ≤ B)
    (hT : 0 ≤ T) (he : 2 ≤ r → v = 0) :
    |T*v/r| ≤ 2*T*B * shell 0 2 r := by
  rcases hr.eq_or_lt with h|h
  · rw [← h,div_zero,abs_zero]
    exact mul_nonneg (by positivity) (shell_nonneg _ _ _)
  rcases le_total r 2 with ha|ha
  · exact shell_cost le_rfl ⟨h,ha⟩ hB hv hT
  rw [he ha,mul_zero,zero_div,abs_zero]
  exact mul_nonneg (by positivity) (shell_nonneg _ _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Mass
end
