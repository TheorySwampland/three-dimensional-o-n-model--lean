module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Cubic.Exact.Gram

/-! Perform one actual wall contraction on an open state. Both changes
of basis cancel against the transported inverse. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic.Exact

open Network Diagram WordJet PowerSeries Finset
open Network.Flow.Mark (Book)
open Recovery.Letter.Restart.Symmetry (Group3)
open Cut.Free (functional)
open scoped Classical Matrix

variable {κ : Type} [Fintype κ] [DecidableEq κ]
    {s s' : Shape} {x : Data s} {y : Data s'} {a : Group3}
    {b : Book κ} {T : Matrix κ κ ℝ}

def erase (b : Book κ) (f : ReadingAt s) (i : Chain s) (j : ℕ) (v : AlgebraAt s) : AlgebraAt s :=
  let W := (b.scheme s).wall i j
  v - ∑ k, (∑ l, Arm.inverse (W.matrix C f) k l *
    functional f (value b f (W.outside l) * v)) • value b f (W.inside k)

theorem value_erase (b : Book κ) (f : ReadingAt s) (i : Chain s) (j : ℕ) (P : Script s κ) :
    value b f (((b.scheme s).wall i j).erase P) = erase b f i j (value b f P) :=
  Cut.Free.erase C (functional f) id (gate b f) ((b.scheme s).wall i j) P

theorem erase_smul (b : Book κ) (f : ReadingAt s) (i : Chain s) (j : ℕ)
    (r : Direction) (v : AlgebraAt s) :
    erase b f i j (r • v) = r • erase b f i j v := by
  rw [erase,erase,smul_sub,Finset.smul_sum]
  refine congrArg (_ - ·) (sum_congr rfl fun k _ => ?_)
  rw [smul_smul,mul_sum]
  refine congrArg (· • _) (sum_congr rfl fun l _ => ?_)
  rw [mul_smul_comm,map_smul,smul_eq_mul,mul_left_comm]

namespace Rotation

variable (h : Rotation b a T) (p : Motion a x y) (g : ReadingAt s')
include h

theorem response (i : Chain s) (j : ℕ) (v : AlgebraAt s) (l : κ) :
    functional (pull p g) (value b (pull p g) (((b.scheme s).wall i j).outside l) * v) =
      ∑ n, T.map C n l *
        functional g (value b g (((b.scheme s').wall (p.ring i) j).outside n) * carry p v) := by
  rw [pair,map_mul,h.rear_value p _ g,sum_mul,map_sum]
  exact sum_congr rfl fun n _ => by rw [smul_mul_assoc,map_smul,smul_eq_mul]

set_option maxHeartbeats 1000000 in
theorem erase_eq (i : Chain s) (j : ℕ) (v : AlgebraAt s) :
    carry p (erase b (pull p g) i j v) = erase b g (p.ring i) j (carry p v) := by
  simp only [erase,map_sub,map_sum,map_smul,h.inverse p g,h.response p g,h.front_value p _ g]
  exact congrArg (carry p v - ·) (contract h.valid
    (Arm.inverse (((b.scheme s').wall (p.ring i) j).matrix C g))
    (fun l => functional g (value b g (((b.scheme s').wall (p.ring i) j).outside l) * carry p v))
    (fun k => value b g (((b.scheme s').wall (p.ring i) j).inside k)))

theorem packet (i : Chain s) (N : ℕ) (r : Direction) {P : Script s κ} {Q : Script s' κ}
    (he : carry p (value b (pull p g) P) = r • value b g Q) :
    carry p (value b (pull p g) (Cut.Wall.packet ((b.scheme s).wall i) P N)) =
      r • value b g (Cut.Wall.packet ((b.scheme s').wall (p.ring i)) Q N) := by
  induction N with
  | zero => exact he
  | succ N ih =>
    rw [Cut.Wall.packet,Cut.Wall.packet,value_erase,value_erase,h.erase_eq p g,ih,erase_smul]

end Rotation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic.Exact
end
