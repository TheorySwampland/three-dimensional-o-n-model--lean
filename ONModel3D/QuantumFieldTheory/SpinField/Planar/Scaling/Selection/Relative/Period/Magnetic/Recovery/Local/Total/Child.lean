module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Total.Window
import Mathlib.Tactic.Linarith

/-! Moving through a child frame translates the insertion center and multiplies its aperture. The two orders of placement agree on all graph measures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Total

open Network Network.Flow Finset Module
open UniqueCFT.Rigidity.Arc (Jet)
open Flow.Slot (Mass point)
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Placement (Layout place stack)
open Report (vacuum)
open Initial.Place (blank)
open scoped Classical

variable {κ : Type} {F : Network.Flow.Frame κ} {q u v s : ℝ} {n k : ℕ}
    (L : Layout F u u k) (η : Wide) (hA : 1 ≤ F.protect) (hq : q < 1/2)

variable {a : Spacing} (h : Margin F q v u s a) (i : Fin k) (hu : u < 1/2)

def applyOne {x z : ℝ} (M : Layout F x z 1)
    (η : Wide) (hA : 1 ≤ F.protect) (hx : x < 1/2) (V : Mass F x) : Mass F z :=
  M.product η hA hx (fun _ => V)

def shrink (i : Fin k) (q : ℝ) (hq : 0 ≤ q) : Layout F q q 1 where
  center _ := 0
  scale _ := L.scale i
  small _ := L.small i
  period _ := L.period i
  inside _ := by rw [norm_zero,zero_add]; exact mul_le_of_le_one_left hq (L.small i)
  apart a b h := (h (Subsingleton.elim _ _)).elim

variable (hf : ∀ i, ‖L.center i‖ + (L.scale i).val*v ≤ v)

def move (hf : ∀ i, ‖L.center i‖ + (L.scale i).val*v ≤ v) (i : Fin k) (y : cube v) : cube v :=
  ⟨L.center i + (L.scale i).val • y.val,by
    rw [mem_cube]
    refine lt_of_le_of_lt (norm_add_le _ _) ?_
    rw [norm_smul_of_nonneg (L.scale i).property.le]
    have ht := mul_lt_mul_of_pos_left (mem_cube.mp y.property) (L.scale i).property
    exact (add_lt_add_right ht _).trans_le (hf i)⟩

theorem apply_point {x z : ℝ} (M : Layout F x z 1) (hx : x < 1/2) (w : Flow.Slot.Local F x) :
    applyOne M η hA hx (point η w) = point η (M.assemble (fun _ => w)) :=
  M.product_point η hA hx (fun _ => w)

theorem order_atom (y : cube v) (w : Flow.Slot.Local F q) :
    (single L i).assemble (fun _ => (head h y).assemble (fun _ => w)) =
      (head h (move L hf i y)).assemble
        (fun _ => (shrink L i q h.positive.le).assemble (fun _ => w)) := by
  apply Subtype.ext
  unfold Layout.assemble
  simp only [Local.Point.stack_one,Layout.families]
  change place (L.center i) (L.scale i) (place y.val a w.val) =
    place (move L hf i y).val a (place 0 (L.scale i) w.val)
  let b := L.scale i * a
  rw [Local.Point.place_twice (c := b) (z := (move L hf i y).val) rfl rfl,
    Local.Point.place_twice (c := b) (z := (move L hf i y).val)
      (by rw [smul_zero,add_zero]) (mul_comm _ _)]

theorem chain {x z : ℝ} (M : Layout F q x 1) (N' : Layout F x z 1)
    (hx : x < 1/2) (t : Table.Map (Flow.Slot.Local F z)) :
    Initial.Tested (fun w =>
      N.eval _ (applyOne N' η hA hx (applyOne M η hA hq w)) t) := by
  obtain ⟨a,ha⟩ := unary η hA hx N' t
  obtain ⟨b,hb⟩ := unary η hA hq M a
  exact ⟨b,fun w => (ha _).trans (hb w)⟩

theorem order (y : cube v) (X : Mass F q) :
    applyOne (single L i) η hA hu (applyOne (head h y) η hA hq X) =
      applyOne (head h (move L hf i y)) η hA hq
        (applyOne (shrink L i q h.positive.le) η hA hq X) := by
  refine N.ext fun t => ?_
  refine congrFun ((chain η hA hq _ _ hu t).ext_point η (chain η hA hq _ _ hq t) ?_) X
  intro w
  simp only [apply_point]
  rw [order_atom L h i hf]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Total
end
