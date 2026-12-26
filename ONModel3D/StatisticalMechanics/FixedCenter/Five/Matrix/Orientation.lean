module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Matrix.Velocity
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Matrix.Stack
import Mathlib.Tactic

/-! Choosing the sign of the velocity keeps the upper quadratic slope
uniform, both on the forward step and on the short reverse step. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Linear

open Matrix Set
open scoped NNReal

variable {ι κ : Type*} {s r D K H : ℝ} {u : (ι → ℝ) → ι → ℝ}

def orientation (s : ℝ) : ℝ := if s ≤ 1 / 2 then 1 else -1

theorem orientation_sq (s : ℝ) : orientation s ^ 2 = 1 := by
  unfold orientation
  split <;> norm_num

theorem abs_orientation (s : ℝ) : |orientation s| = 1 := by
  unfold orientation
  split <;> norm_num

def oriented (s : ℝ) (u : (ι → ℝ) → ι → ℝ) (x : ι → ℝ) : ι → ℝ := orientation s • u x

theorem oriented_of_le (hs : s ≤ 1 / 2) : oriented s u = u := by
  funext x
  rw [oriented, orientation, ite_eq_left hs, one_smul]

theorem oriented_of_gt (hs : ¬s ≤ 1 / 2) : oriented s u = -u := by
  funext x
  rw [oriented, orientation, ite_eq_right hs, neg_smul, one_smul, Pi.neg_apply]

def Step (s r : ℝ) : Prop := r = 1 ∨ -(s * (1 - s)) ≤ r ∧ r ≤ 0

theorem step_forward (s : ℝ) : Step s 1 := Or.inl rfl

theorem step_reverse {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hs : ℓ ≤ s * (1 - s)) : Step s (-ℓ) :=
  Or.inr ⟨neg_le_neg hs, neg_nonpos.mpr hℓ⟩

variable [Fintype ι]

structure FieldBound (u : (ι → ℝ) → ι → ℝ) (s D : ℝ) : Prop where
  nonneg : 0 ≤ D
  upper : UpperField u ((1 - s)⁻¹ + D)
  lower : UpperField (-u) (s⁻¹ + D)

theorem Chart.fieldBound {w d e : ι → ℝ → ℝ} (h : Chart w d e K) (hs : s ∈ Ioo (0 : ℝ) 1)
    (hu : UpperField u (1 - s)⁻¹) (hl : UpperField (-u) s⁻¹)
    (hb : ∀ x i, |u x i| ≤ H) (hH : 0 ≤ H) :
    FieldBound (velocity w d u) s (2 * K * H) where
  nonneg := mul_nonneg (mul_nonneg (by norm_num) h.nonneg) hH
  upper := h.upper_velocity hu (inv_nonneg.mpr (sub_nonneg.mpr hs.2.le)) hb
  lower := by
    rw [← velocity_neg]
    exact h.upper_velocity hl (inv_nonneg.mpr hs.1.le)
      (fun x i => by simpa using hb x i)

theorem FieldBound.stack [Fintype κ] (h : FieldBound u s D) :
    FieldBound (stack κ u) s D := ⟨h.nonneg, h.upper.stack, h.lower.stack⟩

theorem FieldBound.forward (h : FieldBound u s D) :
    UpperField (oriented s u) (2 + D) := by
  by_cases hs : s ≤ 1 / 2
  · rw [oriented_of_le hs]
    apply h.upper.mono
    have hp : 0 < 1 - s := by linarith
    exact add_le_add_left (by rw [inv_le_iff_one_le_mul₀ hp]; linarith) _
  rw [oriented_of_gt hs]
  apply h.lower.mono
  have hp : 0 < s := by linarith
  exact add_le_add_left (by rw [inv_le_iff_one_le_mul₀ hp]; linarith) _

theorem FieldBound.reverse (h : FieldBound u s D) (hs : s ∈ Ioo (0 : ℝ) 1) :
    UpperField (-oriented s u) ((s * (1 - s))⁻¹ + D) := by
  have hs' := sub_pos.mpr hs.2
  have hp := mul_pos hs.1 hs'
  by_cases ht : s ≤ 1 / 2
  · rw [oriented_of_le ht]
    have hm := one_div_le_one_div_of_le hp (mul_le_of_le_one_right hs.1.le (sub_le_self _ hs.1.le))
    simp only [one_div] at hm
    exact h.lower.mono (add_le_add_left hm _)
  rw [oriented_of_gt ht, neg_neg]
  apply h.upper.mono
  have hm := one_div_le_one_div_of_le hp (mul_le_of_le_one_left hs'.le hs.2.le)
  simp only [one_div] at hm
  exact add_le_add_left hm _

theorem FieldBound.step (h : FieldBound u s D) (hs : s ∈ Ioo (0 : ℝ) 1)
    (hr : Step s r) : UpperField (fun x => r • oriented s u x) (2 + D) := by
  rcases hr with rfl | ⟨h₁, h₂⟩
  · simpa only [one_smul] using h.forward
  have h' := (h.reverse hs).smul (neg_nonneg.mpr h₂)
  simp only [Pi.neg_apply, neg_smul, smul_neg, neg_neg] at h'
  apply h'.mono
  have hp := mul_pos hs.1 (sub_pos.mpr hs.2)
  have ht : s * (1 - s) ≤ 1 := by nlinarith [sq_nonneg (s - 1 / 2)]
  have hu : -r ≤ s * (1 - s) := by linarith
  rw [mul_add]
  have hD := mul_le_of_le_one_left h.nonneg (hu.trans ht)
  have hinv := mul_le_mul_of_nonneg_right hu (inv_nonneg.mpr hp.le)
  rw [mul_inv_cancel₀ hp.ne'] at hinv
  linarith

theorem lipschitzWith_oriented {B : ℝ≥0} (s : ℝ) (h : LipschitzWith B u) :
    LipschitzWith B (oriented s u) := by
  unfold oriented orientation
  split
  · simpa
  · simp only [neg_smul, one_smul]
    exact h.neg

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Linear
