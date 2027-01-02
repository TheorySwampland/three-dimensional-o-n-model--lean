module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.CellTime
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Horizon.Probe
import Mathlib.Tactic.Linarith

/-! The exact logarithmic window at a displaced row contains every fixed exponential panel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Scope

open Filter Asymptotics
open Meet (PositiveScale window)
open Actual.Ancestor.Horizon (Wide)
open Actual.Ancestor.Shift.Scale (Bounded Rapid radius bounded_radius rapid_radius constant positive)
open Real (exp)
open scoped Topology

variable {l g : Filter ℕ} {w J a : ℕ → ℝ} {R S j : ℕ → ℕ}
    {b m d P : ℕ}

def scale (j : ℕ → ℕ) := Lag.cellScale (fun s => j s+1)

theorem exact_window (j : ℕ → ℕ) : window (scale j) = fun s => (j s:ℝ) := by
  funext s
  rw [scale,Lag.cell_log,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]

structure Window (l : Filter ℕ) (a : ℕ → ℝ) (R S : ℕ → ℕ) : Prop where
  live : PositiveScale l a
  time : window a =o[l] fun s => (R s:ℝ)
  space : ∀ b, ∀ᶠ s in l, radius a b s ≤ S s

theorem position (h : Wide g l w J (Lag.cellScale j) R S) :
    Window l (scale j) (fun s => R (Depth.move (-(j s:ℤ)) s))
      (fun s => S (Depth.move (-(j s:ℤ)) s)) := by
  have ht := Lag.cell_top h
  have ha : PositiveScale l (scale j) :=
    Lag.cell_positive (tendsto_atTop_mono (fun s => Nat.le_succ (j s)) ht)
  have hi : ∀ᶠ s in l, ((-(j s:ℤ)).natAbs:ℝ) ≤ (2:ℕ)*window (Lag.cellScale j) s := by
    filter_upwards [h.active.large] with s hs
    simp only [Int.natAbs_neg,Int.natAbs_natCast,Nat.cast_ofNat,Lag.cell_log] at *
    linarith
  refine ⟨ha,?_,fun b => ?_⟩
  · refine isLittleO_iff.mpr fun δ hδ => ?_
    filter_upwards [hi,h.shifted 2 (2*δ⁻¹),h.active.large] with s hs ht hw
    rw [exact_window,Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg (Nat.cast_nonneg _)]
    apply (inv_mul_le_iff₀ hδ).mp
    have he := ht _ hs
    have hl : (j s:ℝ) ≤ 2*window (Lag.cellScale j) s := by
      simpa only [Int.natAbs_neg,Int.natAbs_natCast,Nat.cast_ofNat] using hs
    linarith only [he,mul_le_mul_of_nonneg_left hl (inv_pos.mpr hδ).le]
  filter_upwards [hi,h.bounded_fit (bounded_radius h.active (2*b)) 2] with s hs ht
  refine le_trans ?_ (ht _ hs)
  have hl : (j s:ℝ) ≤ 2*window (Lag.cellScale j) s := by
    simpa only [Int.natAbs_neg,Int.natAbs_natCast,Nat.cast_ofNat] using hs
  unfold radius
  rw [exact_window,Nat.cast_mul,Nat.cast_ofNat]
  exact Nat.ceil_mono (Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) b)]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Scope
end
