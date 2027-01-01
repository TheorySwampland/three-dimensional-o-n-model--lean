module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Power.Physical
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A signed row with a small-test bound. The additional loss
in the first moment does not grow with the requested precision. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability

open Finset Filter Reference
open Reverse (normAt normAt_nonneg normAt_mono lift)
open Update.Dual (Priced)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {N M s k l d u t n j : ℕ} {B C D L a : ℝ}
    {q z : Letters A} {F G : Reverse.Row A s}

def Fine (q : Letters A) (k d t l : ℕ) (C : ℝ) (F : Reverse.Row A s) : Prop :=
  ∀ N (h : N ≤ s) (f : Reverse.Test A N), ∀ a ∈ Set.Ioc (0:ℝ) 1, ∀ B ≥ (0:ℝ),
    normAt q k f ≤ B → normAt q 1 f ≤ a^(t+l)*B →
    |F (lift h f)| ≤ C*(1+(N:ℝ))^d*(a^t*B)

namespace Fine

theorem priced (h : Fine q k d t l C F) (hk : 1 ≤ k) : Priced q k d C F := by
  intro N hN f
  simpa only [one_pow,one_mul] using h N hN f 1 ⟨one_pos,le_rfl⟩ _
    (normAt_nonneg q k f) le_rfl (by simpa only [one_pow,one_mul] using normAt_mono q hk f)

theorem cost (h : Fine q k d t l C F) (hk : 1 ≤ k) (hz : F 1 = 0) : Reverse.Cost q k d C F :=
  ⟨hz,h.priced hk⟩

theorem mono (h : Fine q k d t l C F) (hC : 0 ≤ C) (hk : k ≤ j)
    (hd : d ≤ n) (hl : l ≤ u) (hD : C ≤ D) : Fine q j n t u D F := by
  intro N hN f a ha B hB hf hx
  refine (h N hN f a ha B hB ((normAt_mono q hk f).trans hf)
    (hx.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one ha.1.le ha.2 (Nat.add_le_add_left hl t)) hB))).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul hD
    (pow_le_pow_right₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)) hd)
    (by positivity) (hC.trans hD)) (mul_nonneg (pow_nonneg ha.1.le _) hB)

theorem average (hq : ∀ S x, 0 < entries q S x) (s t : ℕ) :
    Fine q 2 0 t 0 1 (Update.average hq s) := by
  intro N hN f a _ B _ _ hf
  have h := Update.Power.average_priced hq s one_pos N hN f
  simp only [pow_zero,mul_one,one_mul,Nat.add_zero] at h hf ⊢
  exact h.trans hf

theorem zero (hC : 0 ≤ C) : Fine q k d t l C (0 : Reverse.Row A s) := by
  intro N _ _ a ha B hB _ _
  rw [LinearMap.zero_apply,abs_zero]
  exact mul_nonneg (by positivity) (mul_nonneg (pow_nonneg ha.1.le _) hB)

theorem add (h : Fine q k d t l C F) (g : Fine q k d t l D G) :
    Fine q k d t l (C+D) (F+G) := by
  intro N hN f a ha B hB hf hx
  rw [LinearMap.add_apply,add_mul,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h N hN f a ha B hB hf hx) (g N hN f a ha B hB hf hx))

theorem scale (h : Fine q k d t l C F) (c : ℝ) :
    Fine q k d t l (|c| * C) (c • F) := by
  intro N hN f a ha B hB hf hx
  rw [LinearMap.smul_apply,smul_eq_mul,abs_mul,mul_assoc |c|,mul_assoc |c|]
  exact mul_le_mul_of_nonneg_left (h N hN f a ha B hB hf hx) (abs_nonneg _)

theorem sum {I : Type} {V : I → Reverse.Row A s} {P : I → ℝ} {T : Finset I}
    (h : ∀ i ∈ T, Fine q k d t l (P i) (V i)) :
    Fine q k d t l (∑ i ∈ T, P i) (∑ i ∈ T, V i) := by
  intro N hN f a ha B hB hf hx
  rw [LinearMap.sum_apply,sum_mul,sum_mul]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => h i hi N hN f a ha B hB hf hx)

end Fine

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability
end
