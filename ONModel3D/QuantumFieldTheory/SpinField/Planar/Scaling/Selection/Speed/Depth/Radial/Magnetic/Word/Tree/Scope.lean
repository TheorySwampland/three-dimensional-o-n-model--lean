module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Tree.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Layer.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Plot
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The rescaled gap integral controls the smallest physical radius of
every branch. The same bound applies after passing from a family label
to its drawing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Tree

open Critical Filter Network StatisticalMechanics Stress
open QFTInfra.Foundation (Point radius)
open Network.Diagram (Shape Data Branch Leg Chain first last center size Valid)
open Network.Diagram

variable {κ : Type*} {F : Flow.Frame κ} {B : ℕ}

/-- Conversion from graph size to logarithmic distance in physical units. -/
def scope (F : Flow.Frame κ) : ℝ :=
  (Flow.gapRate F.ratio.val * Volume.unitVolume)⁻¹ + Real.log F.period

theorem scope_pos (F : Flow.Frame κ) : 0 < scope F := add_pos_of_pos_of_nonneg
  (inv_pos.mpr (mul_pos (Flow.gapRate_pos F.ratio.val) Volume.unitVolume_pos)) (Real.log_nonneg F.period_gt.le)

theorem first_lower (t : F.Tone) (i : Fin t.val.val.1) :
    Real.exp (-(scope F * F.size t)) ≤ (t.val.val.2 i).first := by
  let x := t.val.val.2
  let D := Flow.breadth F.ratio.val x
  let r := (x i).first
  let g := Flow.gapRate F.ratio.val
  have hg : 0 < g := Flow.gapRate_pos _
  have hD : 1 ≤ D := t.val.property.2.1
  have hr : 0 < r := (x i).first_pos
  have hB : 1 ≤ F.ratio.val := one_le_pow₀ F.period_gt.le
  have hu : r ≤ D := (Flow.Item.first_le hB _).trans (Flow.last_le_breadth _ x i)
  have h₁ : Volume.unitVolume * Real.log (D/r) ≤ Flow.gaps x D :=
    Volume.log_le (fun j => (x j).center) (fun j => (x j).first) D (fun _ => Flow.Item.first_pos _) i hu
  have h₂ : g * Flow.gaps x D ≤ F.size t := by
    change _ ≤ (1 + Fintype.card (Fin t.val.val.1) + Flow.count x : ℝ) + g * Flow.gaps x D
    exact le_add_of_nonneg_left (by positivity)
  have h₃ : Real.log (D/r) ≤ (g * Volume.unitVolume)⁻¹ * F.size t := by
    rw [le_inv_mul_iff₀ (mul_pos hg Volume.unitVolume_pos),mul_assoc]
    exact (mul_le_mul_of_nonneg_left h₁ hg.le).trans h₂
  have h₄ : (g * Volume.unitVolume)⁻¹ * F.size t ≤ scope F * F.size t :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Real.log_nonneg F.period_gt.le))
      (F.size_nonneg t)
  have h₅ := h₃.trans h₄
  rw [Real.log_div (zero_lt_one.trans_le hD).ne' hr.ne'] at h₅
  exact (Real.le_log_iff_exp_le hr).mp (by linarith only [Real.log_nonneg hD,h₅])

theorem last_upper (t : F.Tone) (i : Fin t.val.val.1) :
    (t.val.val.2 i).last F.ratio.val ≤ Real.exp (scope F * F.size t) := by
  have h₂ : 1 ≤ F.size t := Flow.expense_nonneg _ _
  refine (Flow.last_le_breadth F.ratio.val t.val.val.2 i).trans (t.val.property.2.2.le.trans ?_)
  refine (Real.log_le_iff_le_exp F.period_pos).mp ?_
  exact (le_add_of_nonneg_left
    (inv_pos.mpr (mul_pos (Flow.gapRate_pos F.ratio.val) Volume.unitVolume_pos)).le).trans
      (le_mul_of_one_le_right (scope_pos F).le h₂)

theorem drawing_within (hB : F.ratio.val = (B:ℝ)) (t : F.Tone) {D : ℝ} (hD : F.size t ≤ D) :
    Within B (scope F * D) (Flow.draw (Flow.kinds t.val.val) t.val.val.2) := by
  have h₁ := mul_le_mul_of_nonneg_left hD (scope_pos F).le
  have hb : 1 ≤ F.ratio.val := one_le_pow₀ F.period_gt.le
  intro i
  rw [← hB,Flow.size_draw]
  constructor
  · refine (Real.exp_le_exp.mpr (neg_le_neg h₁)).trans ((first_lower t (Flow.owner (Flow.kinds t.val.val) (first i))).trans ?_)
    exact le_mul_of_one_le_right (Flow.Item.first_pos _).le (one_le_pow₀ hb)
  exact (Flow.size_le (P := Flow.kinds t.val.val) (x := t.val.val.2) hb (fun _ => rfl) (last i)).trans
    ((last_upper t (Flow.owner (Flow.kinds t.val.val) (last i))).trans (Real.exp_le_exp.mpr h₁))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Tree
end
