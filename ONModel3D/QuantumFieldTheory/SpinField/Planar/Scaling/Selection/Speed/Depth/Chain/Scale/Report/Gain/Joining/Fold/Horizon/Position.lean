module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Horizon.Supply
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability.Broad
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The same estimates hold along arbitrary moving probes, including
those chosen as the location of a maximal discrepancy. -/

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

open Meet.Trajectory (Position)

theorem locate (ha : PositiveScale l a) (i : Position l a) :
    ∃ H : ℕ, ∀ᶠ s in l, ((i.val s).natAbs:ℝ) ≤ H * window a s := by
  obtain ⟨D,_,hd⟩ := i.size
  obtain ⟨H,hH⟩ := exists_nat_ge D
  exact ⟨H,(hd.and ha.large).mono fun _ hs =>
    hs.1.trans (mul_le_mul_of_nonneg_right hH (zero_le_one.trans hs.2))⟩

theorem enlarge (ha : PositiveScale l a) (H : ℕ) {F : ℕ → ℕ}
    (hF : Bounded l a (fun s => (F s:ℝ))) :
    ∃ D : ℕ, H ≤ D ∧ ∀ᶠ s in l, (F s:ℝ) ≤ exp (D * window a s) := by
  obtain ⟨C,_,hc⟩ := hF
  obtain ⟨D,hD⟩ := exists_nat_ge C
  exact ⟨max H D,le_max_left ..,(hc.and ha.large).mono fun _ hs =>
    hs.1.2.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (hD.trans (Nat.cast_le.mpr (le_max_right ..))) (zero_le_one.trans hs.2)))⟩

namespace Wide

variable (h : Wide g l w J a R S)
include h

theorem position (i : Position l a) : Tendsto (fun s => move (i.val s) s) l g := by
  obtain ⟨H,hH⟩ := locate h.active i
  refine tendsto_iff_eventually.mpr fun _ hp => ?_
  exact ((h.move_eventually hp H).and hH).mono fun _ hs => hs.1 _ hs.2

theorem moving_span (hB : 1 ≤ B) (i : Position l a) :
    window a =o[l] fun s => (span R a B s (i.val s):ℝ) := by
  obtain ⟨_,hH⟩ := locate h.active i
  exact h.small_span hB hH

theorem index (B P : ℕ) :
    ∀ᶠ s in l, ∀ i : ℤ, outer a B P s ≤ S (Row.index w J s i) := by
  obtain ⟨_,_,he⟩ := enlarge h.active 0 (outer_bound h.active B P)
  exact Integrability.broad_index h.positive h.common h.spatial h.sub h.active h.order he

end Wide

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Horizon
end
