module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Forest.Tree
import Mathlib.Tactic.Linarith

/-! The first prediction contains all child tests in its inner half. Its successive radii reach exactly the room of the whole chain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product

open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Chain.Scale.Report.Gain.Joining
open Network
open Network.Diagram (Shape Chain Branch Data first last size positive)
open Precision.Forest (room region reading cap budget Control)
open scoped Classical

variable {s : Shape} {A B L C K ρ γ : ℝ} {x : Data s} {i : Chain s}

def guardRadius (B L : ℝ) (x : Data s) (i : Chain s) (n : ℕ) :=
  L * (x.2 i).2.val * B^n

theorem guardRadius_pos (hB : 0 < B) (hL : 1 ≤ L) (x : Data s) (i : Chain s) (n : ℕ) :
    0 < guardRadius B L x i n :=
  mul_pos (mul_pos (zero_lt_one.trans_le hL) (x.2 i).2.property) (pow_pos hB _)

theorem guardRadius_succ (B L : ℝ) (x : Data s) (i : Chain s) (n : ℕ) :
    guardRadius B L x i (n+1) = guardRadius B L x i n * B := by
  rw [guardRadius,guardRadius,pow_succ,← mul_assoc (L * _) (B^n) B]

theorem guard_room (B L : ℝ) (x : Data s) (i : Chain s) :
    room B L x (.inr i) =
      Metric.ball (Volume.center (x.2 i).1) (2 * guardRadius B L x i (s.2.2 i)) := by
  rw [room,cap,guardRadius,mul_assoc L]
  rfl

theorem guard_region (hc : Precision.Forest.Control A B L C K ρ γ) (x : Data s) (i : Chain s) :
    region A B L x (some (.inr i)) ⊆
      Metric.ball (Volume.center (x.2 i).1) (guardRadius B L x i 0 / 2) := by
  have hB : 0 < B := (sq_nonneg A).trans_lt hc.ratio
  have hA : 2 ≤ A := by linarith only [hc.radius,hc.margin]
  have hR : guardRadius B L x i 0 = L * size B x (first (.inr i)) := by
    rw [guardRadius,mul_assoc]
    rfl
  rw [hR]
  refine Set.iUnion₂_subset fun j hj => ?_
  have hd := Diagram.Forest.child_margin hc.outer hc.ratio hj
  have hu := mul_le_mul_of_nonneg_right hc.margin (positive hB x (last j)).le
  have hp := positive hB x (first (.inr i))
  have hs : size B x (first (.inr i)) / A ≤ L * size B x (first (.inr i)) / 2 :=
    (div_le_div_of_nonneg_left hp.le (by norm_num) hA).trans
      (div_le_div_of_nonneg_right (le_mul_of_one_le_left hp.le hc.radius) zero_le_two)
  intro z hz
  have hl := Metric.mem_ball.mp hz
  rw [cap,← mul_assoc] at hl
  rw [Metric.mem_ball]
  have ht := dist_triangle z (Volume.center (Diagram.center x (first j)))
    (Volume.center (Diagram.center x (first (.inr i))))
  rw [dist_comm (Volume.center (Diagram.center x (first j)))
    (Volume.center (Diagram.center x (first (.inr i)))),Volume.dist_center] at ht
  exact ht.trans_lt ((add_lt_add_left (hl.trans_le hu) _).trans
    (by rw [add_comm]; exact hd.trans_le hs))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
