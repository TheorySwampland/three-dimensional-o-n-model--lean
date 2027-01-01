module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Frame.Motion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Moving the supporting circle from one side to the other changes the
rotated pole by a uniformly controlled vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack

namespace Portal

open Set Real Filter Biarc Metric
open Latitude (widths belt)
open Bow.Fan (Chart Wide Sweep radialSize Steady)
open scoped RealInnerProductSpace

variable {C D : ℝ}
namespace Input


def other (i : Input C D) (r : ℝ) :=
  i.target r + (i.b-i.c) • i.convert r (push (i.zoom r) i.g r)

theorem other_pos_change (j : Fin 3) {z : Input C D → ℝ → ℝ}
    (h : Close (basis C D) scale (fun i r => i.target r j) z) :
    Close (basis C D) scale (fun i r => i.other r j) z := by
  refine (h.add ((small_b.sub small_c).mul
    (Close.same scale (convert_bound push_bound j)))).congr ?_ ?_
  · exact Eventually.of_forall fun _ _ _ => rfl
  exact Eventually.of_forall fun _ _ _ => by rw [sub_zero,zero_mul,add_zero]

theorem other_pos : Positive (basis C D) (fun i r => i.other r 2) :=
  (other_pos_change 2 rise_close).positive ref_pos.sqrt decays (Eventually.of_forall pos)

theorem other_image {i : Input C D} {r : ℝ} {Q : Rigid} (hr : r ∈ widths)
    (hq : Q (i.spindle r) = i.target r) (he : ∀ x, Q x = i.convert r x) :
    Q (hub (i.zoom r) i.g r i.b) = i.other r := by
  have hh : hub (i.zoom r) i.g r i.b =
      i.spindle r+(i.b-i.c) • push (i.zoom r) i.g r := by
    rw [spindle,hub_eq (i.normal_one hr),hub_eq (i.normal_one hr),sub_smul]
    abel
  rw [hh,map_add,map_smul,hq,he,other]

def coeff (v : Space) := v 0/v 2
def tilt (v : Space) := -(v 1/v 2)

theorem tariffs {V : Input C D → ℝ → Space}
    (hx : Close (basis C D) scale (fun i r => V i r 0) foot)
    (hy : Close (basis C D) scale (fun i r => V i r 1) (fun _ _ => 0))
    (hz : Close (basis C D) scale (fun i r => V i r 2) (fun i r => √(i.refSq r)))
    (hp : Positive (basis C D) (fun i r => V i r 2)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in (basis C D),
      Tight (ε*i.a) (fun r => coeff (V i r) - pitch i.a (radialSize i.θ i.g r)) ∧
      Tight (ε*i.a) (fun r => tilt (V i r)) := by
  have h := hx.div hz hp ref_pos.sqrt
  have hc : Close (basis C D) scale (fun i r => coeff (V i r))
      (fun i r => pitch i.a (radialSize i.θ i.g r)) := by
    refine h.congr (Eventually.of_forall fun _ _ _ => rfl) ?_
    filter_upwards [short_event,ref_pos.event] with i hi hj r hr
    exact i.ref_pitch hr hi (hj r hr)
  have ht : Close (basis C D) scale (fun i r => tilt (V i r)) (fun _ _ => 0) := by
    refine ((hy.div hz hp ref_pos.sqrt).mul (Close.same scale (Bound.const (-1)))).congr ?_ ?_
    · exact Eventually.of_forall fun _ _ _ => by rw [mul_neg_one]; rfl
    exact Eventually.of_forall fun _ _ _ => by rw [zero_div,zero_mul]
  filter_upwards [tight hc he,tight ht he] with i hi hj
  simp only [sub_zero] at hj
  exact ⟨hi,hj⟩

end Input

end Portal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack
end
