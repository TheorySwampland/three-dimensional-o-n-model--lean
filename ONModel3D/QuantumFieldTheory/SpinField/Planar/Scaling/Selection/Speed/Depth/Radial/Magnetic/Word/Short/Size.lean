module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Short.Rounding
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Geometry.Resolution
import Mathlib.Tactic.Linarith

/-! The depth threshold absorbs the fixed short-unit factor. The
separation margin still works with the new reference distances. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Short

open Critical Network Diagram Cut Magnetic.Word.Geometry
open Finset
open Signal (Simple Mark Part step)
open scoped Classical
open QFTInfra.Foundation (radius)
open Real

variable {s : Shape} {A B : ℝ} {κ : Type} {F : Flow.Frame κ} (τ : Spacing)

def size (B : ℝ) (x : Data s) : Atom s → ℝ
  | .inl i => unit B x (.inl i)
  | .inr p => unit B x (.inr p) * τ.val

theorem size_eq (hB : 0 < B) (x : Data s) (u : Atom s) :
    (label τ B hB x u).2.1.val = size τ B x u := by cases u <;> rfl

theorem comparison (hτ : τ.val ≤ 1) (hB : 0 < B) (x : Data s) (u : Atom s) :
    unit B x u * τ.val ≤ size τ B x u ∧ size τ B x u ≤ unit B x u := by
  have h := mul_le_of_le_one_right (unit_pos hB x u).le hτ
  cases u
  · exact ⟨h,le_rfl⟩
  exact ⟨le_rfl,h⟩

theorem apart (hτ : τ.val ≤ 1) (hB : 0 < B) {ε : ℝ} (he : 0 ≤ ε)
    {x : Data s} {u v : Atom s} (h : Apart B ε x u v) :
    ε * (size τ B x u + size τ B x v) < radius (Signal.place B x u - Signal.place B x v) := by
  rw [Signal.place,Signal.place,sub_sub_sub_cancel_right]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (add_le_add
    (comparison τ hτ hB x u).2 (comparison τ hτ hB x v).2) he) h

theorem sizes (hτ : τ.val ≤ 1) (F : Flow.Frame κ) :
    ∃ D ≥ (1:ℝ), ∀ t : F.Tone, ∀ j ≥ Meet.Weight.start D (F.size t),
      ∀ u : Atom (Contact.form t), Allowed u →
        F.period ^ (-(j:ℝ)/3) ≤ size τ F.ratio.val (scene t) u ∧
          size τ F.ratio.val (scene t) u ≤ F.period := by
  let H := Tree.scope F - log τ.val
  let D := max 1 (3 * H / log F.period)
  have hD : 1 ≤ D := le_max_left _ _
  refine ⟨D,hD,fun t j hj u hu => ?_⟩
  obtain ⟨hu₁,hu₂⟩ := limits t u hu
  obtain ⟨h₁,h₂⟩ := comparison τ hτ F.ratio.property (scene t) u
  refine ⟨le_trans ?_ ((mul_le_mul_of_nonneg_right hu₁ τ.property.le).trans h₁),h₂.trans hu₂⟩
  have h₀ : 3 * H * F.size t ≤ (j:ℝ) * log F.period := by
    rw [← div_le_iff₀ (log_pos F.period_gt),mul_div_right_comm]
    exact (mul_le_mul_of_nonneg_right (le_max_right 1 _) (F.size_nonneg t)).trans
      ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
        (zero_le_one.trans hD)).trans ((Nat.le_ceil _).trans (Nat.cast_le.mpr hj)))
  have hl := mul_le_mul_of_nonpos_left (show 1 ≤ F.size t from Flow.expense_nonneg _ _)
    (log_nonpos τ.property.le hτ)
  rw [← exp_log τ.property,rpow_def_of_pos F.period_pos,← exp_add,exp_le_exp]
  unfold H at h₀
  linarith only [hl,h₀]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Short
end
