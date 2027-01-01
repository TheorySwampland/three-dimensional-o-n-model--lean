module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Housing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Lattice
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The common margin encloses tenable templates on both sides of a reference sphere. Its scale comparison also holds for a singleton template. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room

open Real (exp log)
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Volume (unitVolume unitVolume_pos)
open Filter
open scoped Classical

variable {A B C D E K L M R r d a c ε : ℝ} {k l m n i j : ℕ} {q s : Sphere}
    {u v w : Family}
variable {κ : Type} {F : Frame κ} {b : Fin F.ends.count} {z : Fin w.1}
variable {N : Tuning κ}
open scoped Topology
variable {x y : Point 2}

theorem tone_nat (F : Frame κ) (m : ℕ) : (F.tone m).val = F.period^m :=
  zpow_natCast _ _

theorem hull_size (F : Frame κ) (N : Tuning κ) (s : Sphere) :
    (Motor.hull F N s).2.val = F.period^N.margin * s.2.val := by
  change (F.tone N.margin).val * s.2.val = _
  rw [tone_nat]

theorem Margins.five (h : Margins F N) (hf : Fit F) :
    5 * F.protect ≤ F.period^N.margin := by
  refine le_trans ?_ h.margin
  refine le_trans ?_ (le_mul_of_one_le_right
    (show 0 ≤ 64 * F.protect^2 by positivity) F.period_gt.le)
  nlinarith only [hf.one]

theorem Margins.hull (h : Margins F N) (hf : Fit F) (hw : Proper F w)
    (hs : ∃ p : ℤ, s.2.val = F.period^p)
    (hc : ∀ i, radius ((w.2 i).center-s.1) + F.protect*(w.2 i).last F.ratio.val < 5*s.2.val)
    (hd : w.1 ≠ 0 → s.2.val*F.ends.unit.val ≤ breadth F.ratio.val w.2) :
    Housed F N w (Motor.hull F N s) := by
  refine ⟨hw,power_mul (show ∃ p : ℤ, (F.tone N.margin).val = F.period^p from
    ⟨N.margin,rfl⟩) hs,fun i => ?_,fun hn => ?_⟩
  · refine (hc i).trans_le ?_
    rw [le_div_iff₀ (of_fit hf).pos,hull_size,mul_right_comm]
    exact mul_le_mul_of_nonneg_right (h.five hf) s.2.property.le
  rw [hull_size,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hd hn) (pow_pos F.period_pos _).le

theorem unit_power (F : Frame κ) : ∃ p : ℤ, Frame.unit.2.val = F.period^p :=
  ⟨0,(zpow_zero _).symm⟩

theorem facing_proper (hf : Fit F) (hp : Slot.Placement F (1/3))
    (i j : Fin F.ends.count) :
    Proper F (F.ladder (F.ends.outer i) (F.ends.inner j) 0) := by
  rw [Frame.ladder]
  refine ⟨Legal.join ((hf.outer i).legal _) ((hf.inner j).legal _) ?_,
    Slot.tuned_join F (tuned_pattern hp (unit_power F) _) (tuned_pattern hp (unit_power F) _)⟩
  refine FreePair.separated (q := Frame.unit)
    (r := 7/4*Frame.unit.2.val) (fun a => (upper_template hf Frame.unit i a).1) (fun a => ?_)
  exact (lower_template hf Frame.unit j a).trans
    (mul_lt_mul_of_pos_right (by norm_num) Frame.unit.2.property)

theorem Margins.facing (h : Margins F N) (hf : Fit F) (hp : Slot.Placement F (1/3))
    (a : Fin F.ends.count × Fin F.ends.count) :
    Housed F N (Motor.facing F N a).1 (Motor.facing F N a).2 := by
  change Housed F N (F.ladder (F.ends.outer a.1) (F.ends.inner a.2) 0) (Motor.hull F N Frame.unit)
  refine h.hull hf (facing_proper hf hp a.1 a.2) (unit_power F) ?_ ?_
  · rw [Frame.ladder]
    intro i
    cases i using Fin.addCases with
    | left i =>
      simp only [join,Fin.append_left]
      exact (upper_template hf Frame.unit a.1 i).2
    | right i =>
      simp only [join,Fin.append_right]
      exact (lower_template hf Frame.unit a.2 i).trans
        (mul_lt_mul_of_pos_right (by norm_num) Frame.unit.2.property)
  rw [Frame.ladder]
  intro hn
  let w := join ((F.ends.outer a.1).at F.ends.unit Frame.unit)
    ((F.ends.inner a.2).at F.ends.unit Frame.unit)
  let i : Fin w.1 := ⟨0,Nat.pos_of_ne_zero hn⟩
  have he (j : Fin w.1) : (w.2 j).last F.ratio.val = F.ends.unit.val * Frame.unit.2.val := by
    cases j using Fin.addCases <;> simp only [w,join,Fin.append_left,Fin.append_right] <;> rfl
  exact (mul_comm _ _).le.trans ((he i).ge.trans (last_le_breadth F.ratio.val w.2 i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room
end
