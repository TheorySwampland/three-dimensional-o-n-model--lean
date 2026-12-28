module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Bulk.Vector
import Mathlib.Tactic.Positivity

/-! Changing one input letter is bounded on the reference second
moment, uniformly in the observation window. The estimate comes
from the channel before the observed layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Bulk

open Reference Reading Fisher Erase MeasureTheory Finset
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q p : Letters A} {b : ℕ} {K : Channel b A} {κ : ℝ}
    (a d : A) {U : Finset Site} (i : ↥U) (f : (↥U → A) → ℝ)

theorem entry (hk : K.push p = q) (hκ : 0 < κ) (hf : Floor K κ)
    (x : ↥U → A) : κ * entries q U x ≤ entries q U (toggle a d i x) := by
  rw [← hk,K.update,K.update,mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (array_change a d (fun j => K.rule (y ∘ K.address j)) hκ (fun _ => hf _) i x)
    measureReal_nonneg

theorem swap_norm (hq : ∀ S x, 0 < entries q S x) (hk : K.push p = q)
    (hκ : 0 < κ) (hf : Floor K κ) :
    ‖(Hilbert.tests q).expand U (f ∘ toggle a d i)‖ ≤
      (Real.sqrt κ)⁻¹ * ‖(Hilbert.tests q).expand U f‖ := by
  rw [le_inv_mul_iff₀ (Real.sqrt_pos.mpr hκ)]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow,Real.sq_sqrt hκ.le]
  have he (g : (↥U → A) → ℝ) :
      ‖(Hilbert.tests q).expand U g‖ ^ 2 = ∑ x, entries q U x * (g x)^2 :=
    (Hilbert.sample q hq).norm_expand _ _
  rw [he,he,mul_sum]
  rw [← Equiv.sum_comp (toggle a d i) (fun x => entries q U x * (f x)^2)]
  exact sum_le_sum fun x _ => by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (entry a d i hk hκ hf x) (sq_nonneg _)

theorem change_norm (hq : ∀ S x, 0 < entries q S x) (hk : K.push p = q)
    (hκ : 0 < κ) (hf : Floor K κ) :
    ‖(Hilbert.tests q).expand U (change (toggle a d i) f)‖ ≤
      (1 + (Real.sqrt κ)⁻¹) * ‖(Hilbert.tests q).expand U f‖ := by
  change ‖(Hilbert.tests q).expand U (f - f ∘ toggle a d i)‖ ≤ _
  rw [← Tests.expand_sub,add_mul,one_mul]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl (swap_norm a d i f hq hk hκ hf))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Bulk
