module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Weak
import Mathlib.Tactic.Ring

/-! A single sequence of reports on the true angular sample. At an
allowed step it is updated by the fixed private channel. Otherwise
it starts again with the initial reader at the new physical mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain

open Critical MeasureTheory Real Reference
open Recovery.Layer.Band
open Recovery.Letter (Sensor Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Classical

/-- Half-width after each odd block update. -/
def radius (r L : ℕ) : ℕ → ℕ
  | 0 => L
  | n+1 => Tree.combine r (radius r L n)

theorem physical (r L n : ℕ) :
    mesh (log (width L)) (log (width r)) n = Meet.Restart.mesh (radius r L n) := by
  have hw (k : ℕ) : 0 < (width k : ℝ) := Nat.cast_pos.mpr (width_pos _)
  have he : exp (time (log (width L)) (log (width r)) n) = width (radius r L n) := by
    induction n with
    | zero => simp [time,radius,exp_log (hw L)]
    | succ n ih => rw [time_succ,exp_add,ih,exp_log (hw r),radius,Tree.width_combine,Nat.cast_mul]
  apply Subtype.ext
  change exp (-(time _ _ n)) = (width (radius r L n) : ℝ)⁻¹
  rw [exp_neg,he]

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {b r : ℕ} (P : ℕ → Prop) (K : Channel b A) (q : ℕ → Letters A)

/-- At an allowed step the previous law is advanced, including all
correlations between distinct sites. -/
def run : ℕ → Letters A
  | 0 => q 0
  | n+1 => if P n then K.push (run n) else q (n+1)

/-- All signed layers use this same sequence of physical laws. -/
def orbit (n : ℕ) (j : ℤ) : Letters A := run P K q (move j n)

theorem next (n : ℕ) : orbit P K q (n+1) 0 = orbit P K q n 1 := by
  simp [orbit,move]

theorem center (n : ℕ) : orbit P K q n 0 = run P K q n := by simp [orbit,move]

theorem advance {n : ℕ} (hn : P n) : orbit P K q n 1 = K.push (orbit P K q n 0) := by
  rw [← next,center,center,run,ite_eq_left hn]

variable {T : Channel (width r) A} (hc : Meet.Mixing.Interior T)
    {U : Reader A} (ht : Meet.Restart.Tight U)
    {S : LatticeFamily} (hS : IsRawField S) (z : Spacing → Spacing) (L : ℕ)
    (ν : ProbabilityMeasure (SpinConfiguration 2))

/-- The initial law at every mesh, including meshes following a reset. -/
def initial (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (z : Spacing → Spacing) (U : Reader A) (r L n : ℕ) : Letters A :=
  U.sensor.draw (law ν S z (mesh (log (width L)) (log (width r)) n))

def report : ∀ n, Recovery.Letter.Sensor A 0 (radius r L n)
  | 0 => Meet.Restart.sensor ht hS z L
  | n+1 => if P n then (Tree.one (report n) r (Meet.Terminal.rule hc)).output
    else Meet.Restart.sensor ht hS z (radius r L (n+1))

theorem mass (n N : ℕ) (v : Word A N) :
    (report P hc ht hS z L n).mass ν v =
      entries (run P T (initial ν S z U r L) n) (box N) v := by
  induction n generalizing N with
  | zero =>
    rw [run,initial,physical]
    exact Meet.Restart.sensor_mass ht hS L v
  | succ n ih =>
    by_cases hn : P n
    · simp only [report,run,hn,↓reduceIte]
      change (Tree.one (report P hc ht hS z L n) r (Meet.Terminal.rule hc)).output.mass ν v = _
      rw [Meet.Restart.one_mass,Meet.Restart.push hc]
      exact Finset.sum_congr rfl fun w _ => congrArg (· * _) (ih _ w)
    simp only [report,run,hn,↓reduceIte,initial,physical]
    exact Meet.Restart.sensor_mass ht hS _ v

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain
end
