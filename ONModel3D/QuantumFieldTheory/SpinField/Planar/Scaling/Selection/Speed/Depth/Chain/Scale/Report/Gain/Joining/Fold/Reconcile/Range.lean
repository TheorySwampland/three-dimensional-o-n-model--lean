module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Clock
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Domination
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith

/-! Containing the chain, even with both templates empty, bounds the exterior displacement uniformly in the number of marks. The first unmarked bridge is handled by finiteness. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile

open Network
open Network.Flow (Frame Fit)
open Finset

variable {κ : Type} {F : Frame κ} (i j : Fin F.ends.count)

/-- The last mark has radius equal to the penultimate long scale. -/
theorem marked_lower (l : ℕ) :
    F.ratio.val^(l+1) ≤ Flow.breadth F.ratio.val (F.bridge i j (l+1+1)).2 := by
  have h : F.ratio.val * F.ratio.val^l ≤
      Flow.breadth F.ratio.val (Flow.ring (0,F.ratio) (l+1)).2 :=
    Flow.last_le_breadth _ (Flow.ring (0,F.ratio) (l+1)).2 ⟨0,Nat.one_pos⟩
  rw [F.bridge_succ,pow_succ']
  exact h.trans ((Flow.Room.Below.left _ _ _).trans (Flow.Room.Below.left _ _ _)).diameter

theorem marked_upper (h : Fit F) (l : ℕ) :
    Flow.breadth F.ratio.val (F.bridge i j (l+1)).2 ≤ 8 * F.ratio.val^(l+1) := by
  have hs := h.span_bridge (ε := 0) zero_le_one (by rw [zero_mul]; exact F.ends.unit.property.le)
    (by rw [zero_mul]; exact F.ends.unit.property.le) i j l
  have hr : F.ratio.val ≤ 4 * (F.ratio.val * F.ratio.val^l) :=
    (F.summit_ge F.ratio l).trans
      (le_mul_of_one_le_left (F.summit F.ratio l).property.le (by norm_num))
  rw [pow_succ',show (8:ℝ) = 2*4 by norm_num,mul_assoc]
  exact hs.breadth_le F.ratio.property hr

private theorem log_ratio (F : Frame κ) (l : ℕ) :
    Real.logb F.period (F.ratio.val^l) = ((l*F.long : ℕ) : ℝ) := by
  change Real.logb _ ((F.period^F.long)^l) = _
  rw [Real.logb_pow,Real.logb_pow,Real.logb_self_eq_one F.period_gt,mul_one,Nat.cast_mul]

theorem clock_range (h : Fit F) (l : ℕ) :
    (((l+1)*F.long : ℕ) : ℤ) ≤ clock F i j (l+1+1) ∧
      clock F i j (l+1+1) ≤ ⌊Real.logb F.period 8⌋ + (((l+1+1)*F.long : ℕ) : ℤ) := by
  have h₁ := marked_lower i j l
  have h₂ := marked_upper i j h (l+1)
  have h₃ := pow_pos F.ratio.property (l+1)
  have hu := Real.logb_le_logb_of_le F.period_gt (h₃.trans_le h₁) h₂
  rw [Real.logb_mul (by norm_num) (pow_pos F.ratio.property _).ne',log_ratio] at hu
  constructor
  · rw [clock,Flow.period,Int.le_floor,Int.cast_natCast,← log_ratio]
    exact Real.logb_le_logb_of_le F.period_gt h₃ h₁
  · rw [← Int.floor_add_natCast]
    exact Int.floor_mono hu

theorem bridge_upper (h : Fit F) (n : ℕ) :
    Flow.breadth F.ratio.val (F.bridge i j n).2 ≤ 8 * F.ratio.val^n := by
  cases n with
  | succ n => exact marked_upper i j h n
  | zero =>
    have hu := F.ends.unit.property.le
    have h₁ : Flow.Span F.ratio.val 0 1 4 (F.topWord i Flow.Frame.unit.2) := by
      rw [← mul_one (4:ℝ)]
      exact h.span_top (by rw [zero_mul]; exact hu) i Flow.Frame.unit.2
    have h₂ : Flow.Span F.ratio.val 0 1 4 (F.lowWord j) :=
      Flow.Pattern.span_inner (p := F.ends.inner j) (t := Flow.Frame.unit.2)
        (fun k => (h.low j k).le.trans (by norm_num)) le_rfl (by norm_num) h.unit_le
        (by rw [zero_mul]; exact mul_nonneg hu one_pos.le)
    rw [F.bridge_zero,pow_zero,mul_one,show (8:ℝ) = 2 * 4 by norm_num]
    exact (h₁.join h₂).breadth_le one_pos (by norm_num)

theorem clock_le (h : Fit F) (hp : 8 < F.period) (n : ℕ) :
    clock F i j n ≤ ((n*F.long : ℕ) : ℤ) := by
  rw [clock,Flow.period]
  rcases (Flow.breadth_nonneg F.ratio.val (F.bridge i j n).2).eq_or_lt with hz|hz
  · rw [← hz,Real.logb_zero,Int.floor_zero]
    exact Int.natCast_nonneg _
  have hu := Real.logb_le_logb_of_le F.period_gt hz (bridge_upper i j h n)
  rw [Real.logb_mul (by norm_num) (pow_pos F.ratio.property _).ne',log_ratio] at hu
  have he : Real.logb F.period 8 < 1 := by
    rw [Real.logb_lt_iff_lt_rpow F.period_gt (by norm_num),Real.rpow_one]
    exact hp
  refine (Int.floor_mono hu).trans ?_
  rw [Int.floor_add_natCast]
  have ht : ⌊Real.logb F.period 8⌋ ≤ 0 := not_lt.mp (mt Int.floor_pos.mp he.not_ge)
  omega

private theorem endpoint_bound {α : Type} [Finite α] (f g : α → α → ℕ) :
    ∃ C : ℕ, ∀ i j, f i j ≤ C ∧ g i j ≤ C := by
  have h : ∀ᶠ c : ℕ in Filter.atTop, ∀ i j, f i j ≤ c ∧ g i j ≤ c :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j =>
      (Filter.eventually_ge_atTop _).and (Filter.eventually_ge_atTop _)
  exact h.exists

private theorem offset_bound {n r m : ℕ} {a p : ℤ}
    (hl : (n:ℤ) ≤ p) (hu : p ≤ a + (m:ℤ)) (he : m = n+r) :
    ((m:ℤ)-p).natAbs ≤ r+a.natAbs := by omega

private theorem gram_bound {n C : ℕ} {p : ℤ} (h : p.natAbs ≤ C) :
    ((n:ℤ)-p).natAbs ≤ n+C := by omega

set_option maxHeartbeats 700000 in
/-- One radius suffices for all bridge times and for the offsets of all Gram times. -/
theorem lag_bound (h : Fit F) :
    ∃ C : ℕ, ∀ i j : Fin F.ends.count, ∀ l : ℕ,
      (bridgeLag F i j l).natAbs ≤ C ∧ (clock F i j 0).natAbs ≤ C ∧
        (gramLag F i j l).natAbs ≤ (l+1)*F.long + C := by
  obtain ⟨C,hC⟩ := endpoint_bound (fun i j => (bridgeLag F i j 0).natAbs)
    (fun i j => (clock F i j 0).natAbs)
  let a := ⌊Real.logb F.period 8⌋
  refine ⟨max C (F.long+a.natAbs),?_⟩
  intro i j l
  have hg : (clock F i j 0).natAbs ≤ max C (F.long+a.natAbs) :=
    (hC i j).2.trans (le_max_left ..)
  refine ⟨?_,hg,gram_bound hg⟩
  cases l with
  | zero => exact (hC i j).1.trans (le_max_left ..)
  | succ l =>
    obtain ⟨hl,hu⟩ := clock_range i j h l
    exact (offset_bound hl hu (Nat.succ_mul (l+1) F.long)).trans (le_max_right ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile
end
