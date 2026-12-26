module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Step.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Avg.Basic

/-! The exterior average and the weighted shell sum are both finite.
The first-order term thus keeps one common marked site even after
averaging all assignments of the exterior. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd

open Collision.Ring (Zone Stack)
open Replica.Free (Legs)
open NonGaussian.Harmonic.Spatial (point)

theorem avg_zone (P N : List Site) (D : Zone) (n : ℕ) (F : Legs → Legs → Site → ℝ) :
    avg P N (fun X Y => D.sum n (F X Y)) =
      D.sum n (fun i => avg P N (fun X Y => F X Y i)) := by
  simp only [Zone.sum, Ring.avg]
  rw [avg_div, avg_sum P N _ (fun i X Y => D.shape (point n i) * F X Y i)]
  simp only [avg_const_mul]

variable (S : Stack) (ν : State) (z : UnitFn) (n : ℕ) (Γ : Ring.Gauge) (Δ B : ℝ) (P N : List Site) (U V : Legs)

theorem avg_mark_at (i : Site) :
    avg P N (fun X Y => S.mark ν z n (U ++ X) (V ++ Y) i) / normalAt Γ B N.length =
      markedAt S ν z n Γ B P N U V i := by
  simp only [Stack.mark, Ring.marked, markedAt, Fintype.sum_bool, avg_add, add_div, foldedAt,
    Stack.read, List.cons_append]

theorem avg_marked_sum_at (D : Zone) :
    avg P N (fun X Y => D.sum n (S.mark ν z n (U ++ X) (V ++ Y))) / normalAt Γ B N.length =
      D.sum n (markedAt S ν z n Γ B P N U V) := by
  rw [avg_zone P N D n (fun X Y => S.mark ν z n (U ++ X) (V ++ Y)), div_eq_mul_inv, ← D.sum_mul]
  apply congrArg (D.sum n)
  funext i
  rw [← div_eq_mul_inv]
  exact avg_mark_at S ν z n Γ B P N U V i

theorem avg_remainder_at (r : ℝ) (D : Zone) (t : ℝ) :
    avg P N (fun X Y => (S.push r D t).read ν z n (U ++ X) (V ++ Y) -
      (S.read ν z n (U ++ X) (V ++ Y) +
        t * D.sum n (S.mark ν z n (U ++ X) (V ++ Y)))) / normalAt Γ B N.length =
      foldedAt (S.push r D t) ν z n Γ B P N U V -
        (foldedAt S ν z n Γ B P N U V + t * D.sum n (markedAt S ν z n Γ B P N U V)) := by
  rw [avg_sub, avg_add, avg_const_mul, sub_div, add_div, mul_div_assoc, avg_marked_sum_at]
  rfl

theorem avg_mark (i : Site) :
    avg P N (fun X Y => S.mark ν z n (U ++ X) (V ++ Y) i) / normal Δ B N.length =
      marked S ν z n Δ B P N U V i :=
  avg_mark_at S ν z n (Ring.homogeneous Δ) B P N U V i

theorem avg_marked_sum (D : Zone) :
    avg P N (fun X Y => D.sum n (S.mark ν z n (U ++ X) (V ++ Y))) / normal Δ B N.length =
      D.sum n (marked S ν z n Δ B P N U V) :=
  avg_marked_sum_at S ν z n (Ring.homogeneous Δ) B P N U V D

theorem avg_remainder (r : ℝ) (D : Zone) (t : ℝ) :
    avg P N (fun X Y => (S.push r D t).read ν z n (U ++ X) (V ++ Y) -
      (S.read ν z n (U ++ X) (V ++ Y) +
        t * D.sum n (S.mark ν z n (U ++ X) (V ++ Y)))) / normal Δ B N.length =
      folded (S.push r D t) ν z n Δ B P N U V -
        (folded S ν z n Δ B P N U V + t * D.sum n (marked S ν z n Δ B P N U V)) :=
  avg_remainder_at S ν z n (Ring.homogeneous Δ) B P N U V r D t

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd
