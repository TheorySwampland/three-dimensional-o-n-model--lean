module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Time.Word
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.OfFn

/-! The time loop reads two active words and the two intervening gaps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Time

variable {I J : Type}

/-- In the reflected half the active word is read in reverse time order. -/
def loop (L g : ℕ) (i j : Fin L → I) : Fin (2*L+2*g) → Option I :=
  fun t => Fin.append
    (Fin.append (fun p => some (i p)) (fun _ : Fin g => none))
    (Fin.append (fun p => some (j p.rev)) (fun _ : Fin g => none))
    (t.cast (by omega))

theorem loop_first (L g : ℕ) (i j : Fin L → I) (t : Fin L) :
    loop L g i j (((t.castAdd g).castAdd (L+g)).cast (by omega)) = some (i t) := by
  simp only [loop, Fin.cast_cast, Fin.cast_eq_self, Fin.append_left]

theorem loop_gap₁ (L g : ℕ) (i j : Fin L → I) (t : Fin g) :
    loop L g i j (((Fin.natAdd L t).castAdd (L+g)).cast (by omega)) = none := by
  simp only [loop, Fin.cast_cast, Fin.cast_eq_self, Fin.append_left, Fin.append_right]

theorem loop_second (L g : ℕ) (i j : Fin L → I) (t : Fin L) :
    loop L g i j ((Fin.natAdd (L+g) (t.castAdd g)).cast (by omega)) = some (j t.rev) := by
  simp only [loop, Fin.cast_cast, Fin.cast_eq_self, Fin.append_right, Fin.append_left]

theorem loop_gap₂ (L g : ℕ) (i j : Fin L → I) (t : Fin g) :
    loop L g i j ((Fin.natAdd (L+g) (Fin.natAdd L t)).cast (by omega)) = none := by
  simp only [loop, Fin.cast_cast, Fin.cast_eq_self, Fin.append_right]

variable [Fintype J] [DecidableEq J]

private theorem interval_cast (A : I → Matrix J J ℝ) {m n : ℕ}
    (h : m = n) (w : Fin n → I) :
    interval A m (fun t => w (t.cast h)) = interval A n w := by
  subst n
  rfl

private theorem interval_append (A : I → Matrix J J ℝ) {m n : ℕ}
    (u : Fin m → I) (v : Fin n → I) :
    interval A (m+n) (Fin.append u v) = interval A m u * interval A n v := by
  unfold interval
  rw [List.ofFn_comp' (Fin.append u v) A, List.ofFn_fin_append, List.map_append,
    List.prod_append, List.map_ofFn, List.map_ofFn]
  rfl

private theorem interval_const (A : I → Matrix J J ℝ) (n : ℕ) (a : I) :
    interval A n (fun _ => a) = A a ^ n := by
  rw [interval, List.ofFn_const, List.prod_replicate]

theorem loop_interval (A : Option I → Matrix J J ℝ) (L g : ℕ) (i j : Fin L → I) :
    interval A (2*L+2*g) (loop L g i j) =
      interval A L (fun t => some (i t)) * A none ^ g *
      interval A L (fun t => some (j t.rev)) * A none ^ g := by
  unfold loop
  rw [interval_cast]
  simp only [interval_append, interval_const, Matrix.mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Time
end
