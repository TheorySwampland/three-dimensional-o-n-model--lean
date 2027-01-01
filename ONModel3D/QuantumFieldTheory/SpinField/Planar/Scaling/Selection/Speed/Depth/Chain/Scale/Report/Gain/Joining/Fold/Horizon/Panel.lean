module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Horizon.Wide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Shift.Scale.Allowance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The time span is the minimum of the displaced physical depth and the
panel size. A fixed multiple of the panel fits the spatial supply. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Horizon

open Filter Asymptotics Real
open Meet (PositiveScale window)
open Meet.Weight (actual)
open Integrability (cap shorten)
open scoped Topology Classical

variable {w J a : ℕ → ℝ} {R S : ℕ → ℕ} {g l : Filter ℕ}
    {H B P : ℕ} {C c : ℝ}

open Shift.Scale (Bounded Rapid panel radius)

def outer (a : ℕ → ℝ) (B P s : ℕ) := P * (1 + panel a B s)

def span (R : ℕ → ℕ) (a : ℕ → ℝ) (B s : ℕ) (i : ℤ) := min (R (move i s)) (panel a B s)

theorem outer_bound (ha : PositiveScale l a) (B P : ℕ) :
    Bounded l a (fun s => (outer a B P s:ℝ)) := by
  simpa only [outer,Nat.cast_mul,Nat.cast_add,Nat.cast_one] using
    (Shift.Scale.constant ha (Nat.cast_nonneg (α := ℝ) P)).mul
      (((Shift.Scale.constant ha zero_le_one).add (Shift.Scale.panel_bound ha B)) ha)

theorem panel_le (hP : 1 ≤ P) (a : ℕ → ℝ) (B s : ℕ) :
    panel a B s ≤ outer a B P s :=
  (Nat.le_add_left ..).trans (Nat.le_mul_of_pos_left _ hP)

theorem panel_large (ha : PositiveScale l a) (hB : 1 ≤ B) (Z : ℝ) :
    ∀ᶠ s in l, Z * window a s ≤ panel a B s := by
  have hp : Z ≤ |Z| := le_abs_self _
  filter_upwards [ha.large,(Shift.Scale.rapid_radius ha hB one_pos) |Z| (abs_nonneg Z)] with s hs hz
  have hi := neg_le_neg_iff.mp (exp_le_exp.mp hz.2)
  rw [one_mul] at hi
  exact (mul_le_mul_of_nonneg_right hp (zero_le_one.trans hs)).trans
    (hi.trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ (by decide : 0 < 4))))

namespace Wide

variable (h : Wide g l w J a R S)
include h

theorem bounded_fit {F : ℕ → ℕ} (hF : Bounded l a (fun s => (F s:ℝ))) (H : ℕ) :
    ∀ᶠ s in l, ∀ i : ℤ, (i.natAbs:ℝ) ≤ H*window a s → F s ≤ S (move i s) := by
  obtain ⟨D,_,hd⟩ := (Shift.Scale.constant h.active zero_le_one).add hF h.active
  filter_upwards [h.displacement H,h.fit D,hd] with s hi hs he i ht
  have hr := Integrability.fits S s i (hi i ht).1
  have hu := he.2.trans ((exp_le_exp.mpr (hs.trans (h.spatial s))).trans hr)
  exact (Nat.cast_le (α := ℝ)).mp (le_of_add_le_add_left hu)

theorem long (H : ℕ) (hB : 1 ≤ B) (Z : ℝ) :
    ∀ᶠ s in l, ∀ i : ℤ, (i.natAbs:ℝ) ≤ H*window a s →
      Z * window a s ≤ span R a B s i := by
  filter_upwards [h.shifted H Z,panel_large h.active hB Z] with s hs ht i hi
  rw [span,Nat.cast_min]
  exact le_min (hs i hi) ht

end Wide

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Horizon
end
