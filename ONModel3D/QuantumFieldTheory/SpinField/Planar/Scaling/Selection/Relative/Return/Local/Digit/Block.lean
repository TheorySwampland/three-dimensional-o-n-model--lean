module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Digit.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Digit.Neutral
import Mathlib.Tactic.Linarith

/-! Below three the block multiplier and the neutral multiplier are
distinct. At three the two increments intertwine on the same table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Projection

open Critical Reference Module MvPowerSeries Finset
open Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Inner Outer Setup)
open Letter.Period (StationaryCoordinates Neutral)
open UniqueCFT.Rigidity.Arc (QuotientRing)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open LocalTest (regular)
open scoped Classical Matrix

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ d : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r} {he : Outer v} {z : Level s he d}
    (p : Projection z)
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ) (w : Neutral s)

theorem lower (hi : Inner v) (hd : d < 3) (i : EnergyIndex v d) (j : Fin r) :
    a.eval M (p.row i (w.centered j)) = 0 := by
  have h (n : ℕ) (t : ℝ) (ht : t < n) (ht' : t < 3) {z' : Level s he t}
      (q : Projection z') (i : EnergyIndex v t) (j : Fin r) :
      a.eval M (q.row i (w.centered j)) = 0 := by
    induction n generalizing t j with
    | zero =>
      have hg : 0 ≤ t := (modeDegree_range v i.val).1.trans_eq i.property
      exact (ht.not_ge (by simpa only [Nat.cast_zero] using hg)).elim
    | succ n ih =>
      refine q.nonresonant a M w w.centered (w.centered_motion a M) ht' hi ?_ i j
      intro k e he' y P l
      rw [Nat.cast_succ] at ht
      exact ih e (by linarith) (by linarith) P l k
  exact h 3 d (by simpa only [Nat.cast_ofNat] using hd) hd p i j

def table : Matrix (EnergyIndex v d) (Fin r) (QuotientRing (Fin r) a.drift M) :=
  Matrix.of fun i j => a.eval M (p.row i (w.centered j))

theorem match_block {z₃ : Level s he 3} (q : Projection z₃) (hi : Inner v) :
    q.table a M w * (a.eval M).toRingHom.mapMatrix w.increment =
      (a.eval M).toRingHom.mapMatrix z₃.increment * q.table a M w := by
  ext i j
  have hl : Below (s := s) he a M 3 (w.centered j) := by
    intro e ht y P l
    exact P.lower a M w hi (by linarith) l j
  have h := q.compare a M w w.centered (w.centered_motion a M) le_rfl hi j hl i
  rw [Real.rpow_ofNat] at h
  have hp : (0:ℝ) < width m := zero_lt_two.trans v.wide
  have heq := add_left_cancel (smul_right_injective _ (pow_ne_zero 3 hp.ne') h)
  rw [Matrix.mul_apply,Matrix.mul_apply]
  exact (sum_congr rfl fun k _ => mul_comm _ _).trans heq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Projection
end
