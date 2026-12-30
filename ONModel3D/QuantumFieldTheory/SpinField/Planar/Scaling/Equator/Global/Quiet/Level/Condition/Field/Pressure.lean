module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Box
import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Jensen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Jensen's inequality at the initial and final fields, followed by
the transverse response bound, controls the entropy and the exponential
moments of a local change even in an arbitrarily large exterior field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Tilt

open MeasureTheory StatisticalMechanics
open LeeYang (projection mean partition partition_pos)
open LayerBridge.Capacity (mean_sub_le_log_partition log_partition_sub_le mean_const_mul)
open Current.Twist (action continuous_action)
open Sphere.Probe.Box (axial pair response pair_eq)

variable {Λ : Finset Site} {a b : ↥Λ → ℝ} {p : ℝ}

def rise (a b : ↥Λ → ℝ) : ℝ :=
  Real.log (partition (action Λ (a+b))) - Real.log (partition (action Λ a))

theorem added (a b : ↥Λ → ℝ) (σ : Pattern 2 Λ) :
    action Λ (a+b) σ = action Λ a σ + projection b 0 σ := by
  simp only [action,Stiffness.Slab.act,projection,Pi.add_apply,add_mul,Finset.sum_add_distrib,
    add_assoc]

theorem scaled (b : ↥Λ → ℝ) (p : ℝ) (σ : Pattern 2 Λ) :
    projection (p • b) 0 σ = p * projection b 0 σ := by
  simp only [projection,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

theorem bounds (a b : ↥Λ → ℝ) :
    axial a b ≤ rise a b ∧ rise a b ≤ axial (a+b) b := by
  have he : (fun σ => action Λ (a+b) σ - action Λ a σ) = projection b 0 := by
    funext σ
    rw [added,add_sub_cancel_left]
  have h₁ := mean_sub_le_log_partition (continuous_action a) (continuous_action (a+b))
  have h₂ := log_partition_sub_le (continuous_action a) (continuous_action (a+b))
  rw [he] at h₁ h₂
  exact ⟨h₁,h₂⟩

theorem entropy (ha : 0 ≤ a) (hb : 0 ≤ b) : axial (a+b) b - rise a b ≤ pair 0 b b := by
  obtain ⟨_,h,h'⟩ := response ha hb hb
  exact (sub_le_sub_left (bounds a b).1 _).trans (h.trans h')

theorem high (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) :
    rise a (p • b) - p * rise a b ≤ p^2 * pair 0 b b := by
  have ha₁ : axial (a + p • b) (p • b) = p * axial (a + p • b) b := by
    rw [axial,axial,← mean_const_mul]
    exact congrArg _ (funext (scaled b p))
  have ha₂ : pair 0 b (p • b) = p * pair 0 b b := by
    simp only [pair_eq,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hb' : 0 ≤ p • b := fun i => mul_nonneg hp (hb i)
  obtain ⟨_,h,h'⟩ := response ha hb' hb
  refine (sub_le_sub ((bounds a (p • b)).2.trans_eq ha₁)
    (mul_le_mul_of_nonneg_left (bounds a b).1 hp)).trans ?_
  rw [← mul_sub,sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.trans (h'.trans_eq ha₂)) hp

theorem exponential (a b : ↥Λ → ℝ) (p : ℝ) :
    mean (action Λ a) (fun σ => Real.exp (p * (projection b 0 σ - rise a b))) =
      Real.exp (rise a (p • b) - p * rise a b) := by
  have he (σ : Pattern 2 Λ) :
      Real.exp (p * (projection b 0 σ - rise a b)) * Real.exp (action Λ a σ) =
        Real.exp (action Λ (a + p • b) σ) / Real.exp (p * rise a b) := by
    rw [← Real.exp_add,← Real.exp_sub,added,scaled]
    congr 1
    ring
  have hp (f : ↥Λ → ℝ) : 0 < partition (action Λ f) := partition_pos (continuous_action f)
  have hs : rise a (p • b) = Real.log (partition (action Λ (a+p • b))) -
      Real.log (partition (action Λ a)) := rfl
  rw [mean,Real.exp_sub,hs,Real.exp_sub,Real.exp_log (hp _),Real.exp_log (hp _)]
  simp only [he,integral_div]
  rw [div_right_comm]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Tilt
end
