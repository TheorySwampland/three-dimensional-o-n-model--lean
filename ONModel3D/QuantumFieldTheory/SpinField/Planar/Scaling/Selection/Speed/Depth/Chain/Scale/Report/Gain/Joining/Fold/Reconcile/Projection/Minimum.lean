module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Choose the smallest actual terminal depth in the entire signed window.
Its exponential still dominates every prescribed power of the speed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection

open Filter Finset Meet Real
open Meet.Weight (actual threshold)
open Actual.Ancestor.Shift.Scale (Bounded Rapid)
open scoped Classical

variable {g : Filter ℕ} {w J : ℕ → ℝ} {H : ℕ → ℕ}

theorem exists_offset (N H : ℕ → ℕ) (s : ℕ) :
    ∃ n, ∃ t : ℤ, t.natAbs ≤ H s ∧ N (move t s) = n :=
  ⟨_,0,by simp,rfl⟩

def minimum (N H : ℕ → ℕ) (s : ℕ) := Nat.find (exists_offset N H s)

theorem minimum_le (N : ℕ → ℕ) {s : ℕ} {t : ℤ} (ht : t.natAbs ≤ H s) :
    minimum N H s ≤ N (move t s) :=
  Nat.find_min' (exists_offset N H s) ⟨t,ht,rfl⟩

theorem ShortRange.minimum_rapid (h : ShortRange g w H)
    (hw : PositiveScale g w) (hJ : Depth.Common g w J)
    (hu : Depth.Uniform g w 4) (hn : ∀ n, 0 ≤ w n) {c : ℝ} (hc : 0 < c) :
    Rapid g w (fun s => exp (-c * minimum (actual w J) H s)) := by
  intro d hd
  obtain ⟨m,hm⟩ := exists_nat_ge (2*d/c)
  have he : 2*d ≤ c*m := by rw [mul_comm c]; exact (div_le_iff₀ hc).mp hm
  have hr := Coupling.graph_room hw hJ
  filter_upwards [h.window_le hw hJ hu hn,h.move hw hJ (hr.interior m),
    h.move hw hJ hw.large] with s hs hi hl
  refine ⟨(exp_pos _).le,exp_le_exp.mpr ?_⟩
  obtain ⟨t,ht,ht'⟩ := Nat.find_spec (exists_offset (actual w J) H s)
  change actual w J (Depth.move t s) = minimum (actual w J) H s at ht'
  have hw' := zero_le_one.trans (hl t ht)
  rw [← ht',neg_mul,neg_le_neg_iff]
  calc
    _ ≤ d * (2 * window w (Depth.move t s)) := mul_le_mul_of_nonneg_left (hs t ht) hd
    _ = 2*d * window w (Depth.move t s) := by ring
    _ ≤ c*m * window w (Depth.move t s) := mul_le_mul_of_nonneg_right he hw'
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((lower_depth w m _).trans (Nat.cast_le.mpr (hi t ht))) hc.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection
end
