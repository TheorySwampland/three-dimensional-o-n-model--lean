module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Prefix.Resample

/-! Separation via a coupling to a sample with independent local
refresh. The bound is independent of both alphabet sizes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Prefix

open Sparse Filter Finset
open scoped Classical

namespace Reading

variable {Ω : Type} [Fintype Ω] {T : Tree Ω} {V : Reading T} {p : Law Ω} {ε : ℝ}

/-- Couple a true record to two records conditionally resampled over
the local prior. Charge an error only where the observed prefix or
new local symbol changes. -/
def Coupled (V : Reading T) (p : Law Ω) (ε : ℝ) : Prop :=
  ∀ i < T.length, ∃ π : Ω → Ω → Ω → ℝ,
    (∀ x y z, 0 ≤ π x y z) ∧
    (∀ x, ∑ y, ∑ z, π x y z = p.prob x) ∧
    (∀ y z, ∑ x, π x y z = V.shuffle p i y z) ∧
    (∑ x, ∑ y, ∑ z, if T.key i x = T.key i y ∧ V.joint i x = V.joint i z
      then 0 else π x y z) ≤ ε

theorem Coupled.separated (h : V.Coupled p ε) : V.Separated p (2*ε) := by
  intro i hi φ hφ
  obtain ⟨π,h₀,h₁,h₂,h₃⟩ := h i hi
  have hl : ∑ x, p.prob x * φ (T.key i x) (V.joint i x) =
      ∑ x, ∑ y, ∑ z, π x y z * φ (T.key i x) (V.joint i x) := by
    refine sum_congr rfl fun x _ => ?_
    simp only [← h₁, sum_mul]
  have hr : ∑ y, p.prob y * V.conditional p i φ (T.key i y) =
      ∑ x, ∑ y, ∑ z, π x y z * φ (T.key i y) (V.joint i z) := by
    rw [sum_comm (f := fun x y => ∑ z, π x y z * φ (T.key i y) (V.joint i z))]
    refine sum_congr rfl fun y _ => ?_
    rw [V.shuffled, sum_comm (f := fun x z => π x y z * φ (T.key i y) (V.joint i z))]
    exact sum_congr rfl fun z _ => by rw [← sum_mul, h₂]
  rw [hl,hr]
  simp only [← sum_sub_distrib]
  apply le_trans _ (mul_le_mul_of_nonneg_left h₃ (by norm_num : (0:ℝ) ≤ 2))
  simp only [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
  split
  · next he => simp only [he.1,he.2,sub_self,abs_zero,mul_zero,le_refl]
  · rw [← mul_sub, abs_mul, abs_of_nonneg (h₀ x y z), mul_comm (π x y z)]
    exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans
      ((add_le_add (hφ _ _) (hφ _ _)).trans (by norm_num))) (h₀ _ _ _)

end Reading

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Prefix
