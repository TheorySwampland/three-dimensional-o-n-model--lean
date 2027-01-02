module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Difference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Shift.Scale.Bound
import Mathlib.Tactic.Positivity

/-! For fixed degree the loss on the inverse is polynomial in the bound
for the measured entries. Rapid errors absorb this loss before any sum
over lengths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection

open Finset WordJet PowerSeries
open Meet.Graph (Entries inverse_difference)
open scoped Classical Matrix

variable {κ : Type} [Fintype κ] {k : ℕ} {P K E : ℝ}
    {A B D : Matrix κ κ Direction} {T : Matrix κ κ ℝ}

open Filter Meet
open Actual.Ancestor.Shift.Scale (Bounded Rapid constant)

variable {g : Filter ℕ} {w U V : ℕ → ℝ}

theorem bounded_dual (hw : PositiveScale g w) (k : ℕ) (hK : 0 ≤ K) (hu : Bounded g w U) :
    Bounded g w (fun s => dualPrice κ k K (U s)) := by
  let d := (Fintype.card κ:ℝ)
  have hd := constant hw (show 0 ≤ 1+d^2 by positivity)
  have h := constant hw (show 0 ≤ 2*d^2*K by positivity)
  have hc := constant hw (show 0 ≤ 2*K by positivity)
  exact hd.mul ((((constant hw zero_le_one).add (h.mul hu) hw).pow k).mul hc)

theorem bounded_change (hw : PositiveScale g w) (k : ℕ) (hK : 0 ≤ K) (hu : Bounded g w U) :
    Bounded g w (fun s => changePrice κ k K (U s)) := by
  have hd := constant hw (Nat.cast_nonneg (α := ℝ) (Fintype.card κ))
  have hv := bounded_dual (κ := κ) hw k hK hu
  exact (hd.mul hv).add (hd.mul (hu.mul (hd.mul (hv.mul (hd.mul hv))))) hw

theorem pay (hw : PositiveScale g w) (k : ℕ) (hK : 0 ≤ K)
    {ι : Type} [Fintype ι] (P : ι × κ → ℝ) (hu : Bounded g w U) (hv : Rapid g w V) (m : ℕ) :
    ∀ᶠ s in g, price P * (changePrice κ k K (U s) * V s) ≤ w s ^ m := by
  have h := (constant hw (price_pos P).le).times ((bounded_change (κ := κ) hw k hK hu).times hv)
  filter_upwards [h m (Nat.cast_nonneg _),hw.pos] with s hs hp
  refine hs.2.trans ?_
  have he : w s^m = Real.exp (m*Real.log (w s)) := by rw [Real.exp_natCast_mul,Real.exp_log hp]
  rw [he,Real.exp_le_exp]
  unfold window
  linarith only [Nat.cast_nonneg (α := ℝ) m]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection
end
