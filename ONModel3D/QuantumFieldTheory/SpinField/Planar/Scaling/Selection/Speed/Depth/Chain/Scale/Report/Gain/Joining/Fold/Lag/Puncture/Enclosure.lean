module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Read.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The depth multiplier leaves the lower and upper bounds on physical distances unchanged. This permits one choice of the excluded radii for all large depths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture

open Critical Network Filter Real
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (Ready)
open Contact (Words)
open Survey (Index)
open Meet (PositiveScale window)
open scoped Topology

variable {κ : Type} {F : Flow.Frame κ} {b : Book κ} {ε : ℝ}
    {t : F.Tone} {j : ℕ} {u : Words t}
    {l : Filter ℕ} {w : ℕ → ℝ}

/-- One radius encloses the true centers, both reference centers and their
neighborhoods of radius up to one reference length. -/
theorem enclose (hτ : b.unit.val ≤ 1) (hu : Ready ε t j u)
    (i : Index (Contact.marks b t j u)) :
    let a := (Contact.marks b t j u).get i
    let r := (2+11*F.period)*F.period^j
    ‖a.1‖ + a.2.1 ≤ r ∧ ‖Survey.axis a.2.1‖ + a.2.1 ≤ r := by
  obtain ⟨h₁,h₂⟩ := radius hτ hu i
  have hp := F.period_pos
  have hq := pow_pos hp j
  dsimp only
  rw [Magnet.norm_axis]
  constructor <;> linarith only [h₁,h₂,hq,mul_pos hp hq]

theorem clearance (hw : PositiveScale l w) (hτ : b.unit.val ≤ 1) (B : ℕ) :
    ∀ᶠ s in l, ∀ j, ∀ t : F.Tone, F.size t ≤ B * window w s → ∀ u, Ready ε t j u →
    ∀ i : Index (Contact.marks b t j u), 0 < ((Contact.marks b t j u).get i).2.1 →
      F.period^j * exp (-(Tree.scope F*B+1)*window w s) ≤
        (((Contact.marks b t j u).get i).2.1:ℝ) := by
  have he := (tendsto_exp_atTop.comp hw.window_top).eventually_ge_atTop (2/b.unit.val)
  filter_upwards [he] with s hs j t ht u hu i hd
  have h₁ := exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left ht (Tree.scope_pos F).le))
  have h₂ : 2 * exp (-(window w s)) ≤ b.unit.val := by
    rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),mul_comm]
    exact (div_le_iff₀ b.unit.property).mp hs
  have h₃ := (mul_le_mul_of_nonneg_right
    (mul_le_mul h₁ h₂ (by positivity) (exp_pos _).le) (pow_pos F.period_pos j).le).trans
      (unit_lower hτ hu i hd)
  rw [show -(Tree.scope F*B+1)*window w s =
    -(Tree.scope F*(B*window w s)) + -(window w s) by ring,exp_add]
  linarith only [h₃]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture
end
