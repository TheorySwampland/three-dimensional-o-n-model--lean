module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Horizon.Position
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The comparison scale has logarithm one less than the current depth. It covers both the fine and parent insertion boxes throughout the same report window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag

open Filter Asymptotics Meet
open Actual.Ancestor.Horizon (Wide)
open Actual.Ancestor.Shift.Scale (radius)
open Real (exp)
open scoped Topology

variable {l g : Filter ℕ} {w J : ℕ → ℝ} {R S j : ℕ → ℕ}

def cellScale (j : ℕ → ℕ) (s : ℕ) := exp (2 - j s)

theorem cell_log (j : ℕ → ℕ) (s : ℕ) : window (cellScale j) s = j s - 1 := by
  rw [window,cellScale,Real.log_exp]
  ring

theorem cell_positive (hj : Tendsto j l atTop) : PositiveScale l (cellScale j) := by
  refine ⟨.of_forall fun _ => Real.exp_pos _,?_⟩
  have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_natCast_atTop_atTop.comp hj)).const_mul (exp 2)
  rw [mul_zero] at h
  exact h.congr fun s => by rw [cellScale,sub_eq_add_neg,Real.exp_add]; rfl

theorem cell_wide (hw : PositiveScale g w) (hJ : Depth.Common g w J)
    (hS : J ≤ fun s => (Actual.Integrability.cap S s:ℝ))
    (hR : J ≤ fun s => (Actual.Integrability.cap (Actual.Ancestor.Horizon.reserve R) s:ℝ))
    (hl : l ≤ g) (hj : Tendsto j l atTop)
    (ht : ∀ᶠ s in l, j s ≤ Meet.Weight.actual w J s) :
    Wide g l w J (cellScale j) R S := by
  refine ⟨hw,hJ,hS,hR,hl,cell_positive hj,IsBigO.of_norm_eventuallyLE ?_⟩
  filter_upwards [ht,(cell_positive hj).large] with s hs hh
  rw [Real.norm_of_nonneg (zero_le_one.trans hh),cell_log]
  exact (sub_le_self _ zero_le_one).trans (Nat.cast_le.mpr hs)

theorem cell_top (h : Wide g l w J (cellScale j) R S) : Tendsto j l atTop := by
  refine tendsto_atTop.mpr fun n => ?_
  filter_upwards [h.active.window_top.eventually_ge_atTop n] with s hs
  rw [cell_log] at hs
  exact Nat.cast_le.mp (hs.trans (sub_le_self _ zero_le_one))

theorem cell_position (h : Wide g l w J (cellScale j) R S) :
    Tendsto (fun s => move (-(j s:ℤ)) s) l g ∧
      window (cellScale j) =o[l] fun s => (R (move (-(j s:ℤ)) s):ℝ) := by
  have hi : ∀ᶠ s in l, ((-(j s:ℤ)).natAbs:ℝ) ≤ (2:ℕ) * window (cellScale j) s := by
    filter_upwards [h.active.large] with s hs
    simp only [Int.natAbs_neg,Int.natAbs_natCast,Nat.cast_ofNat,cell_log] at *
    linarith
  constructor
  · refine tendsto_iff_eventually.mpr fun _ hp => ?_
    exact ((h.move_eventually hp 2).and hi).mono fun _ hs => hs.1 _ hs.2
  refine isLittleO_iff.mpr fun δ hδ => ?_
  filter_upwards [hi,h.shifted 2 δ⁻¹,h.active.large] with s hs ht hw
  rw [Real.norm_of_nonneg (zero_le_one.trans hw),Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact (inv_mul_le_iff₀ hδ).mp (ht _ hs)

theorem cell_error {j : ℕ} (hj : 4 ≤ j) (L P : ℕ) :
    exp (L * (j:ℝ)) * exp (2 - (j:ℝ)) ^ (2*(P+L)) ≤ exp (-(P:ℝ)*j) := by
  rw [← Real.exp_natCast_mul,← Real.exp_add,Real.exp_le_exp]
  push_cast
  have h : (4:ℝ) ≤ j := by exact_mod_cast hj
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) P),
    mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) L)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag
end
