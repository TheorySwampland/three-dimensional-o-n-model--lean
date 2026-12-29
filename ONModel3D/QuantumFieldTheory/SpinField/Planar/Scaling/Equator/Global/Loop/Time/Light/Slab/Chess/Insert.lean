module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Chess.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Chess.Path.Gram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Chess.Path.Pulse.Definition

/-! # Two local step readings inside the large-period test -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Chess

open Matrix
open scoped ComplexOrder Matrix


variable {S : Type*} {h k l s : ℕ}

def track (x : Box (Fin (h+1) → S) k l) (t : Fin (h+1)) : Box S k l :=
  fun i j => x i j t

abbrev Local (S : Type*) (k l : ℕ) := Box S k l → Box S k l → ℂ

def shot (h p : ℕ) (F G : Local S k l) (j : ℤ) (x : Box (Fin (h+1) → S) k l) : ℂ :=
  pulse h p F G j (track x)

variable [NeZero s]

def firstCell (s k l : ℕ) [NeZero s] (x : ZMod (s*(k+1)) × ZMod (s*(l+1)) → S) :
    Box S k l :=
  fun i j => x (cell s (k+1) (0,i),cell s (l+1) (0,j))

private theorem mark_at (f : Local S k l) (p : ℕ)
    (x : Fin (h+1) → ZMod (s*(k+1)) × ZMod (s*(l+1)) → S) :
    atStep h f p (fun u => firstCell s k l (x u)) =
      atStep h (fun z t => f (firstCell s k l z) (firstCell s k l t)) p x := by
  unfold atStep
  split <;> rfl

theorem inspect_signal (odd : Bool) (m h p : ℕ) (F G : Local S k l) :
    inspect (origin s s (signal odd m (shot h p F G))) =
      probe odd m h p (fun z t => F (firstCell s k l z) (firstCell s k l t))
        (fun z t => G (firstCell s k l z) (firstCell s k l t)) := by
  funext x
  rw [inspect, read_origin]
  change Frequency.signed odd m
    (fun j => pulse h p F G j (fun u => firstCell s k l (x u))) = _
  simp only [pulse,probe,mark_at]

open scoped Matrix.Norms.L2Operator

variable {n : ℕ}

abbrev State (n s k l : ℕ) [NeZero s] := Flat.Layer n (period s k) (period s l)

/-- Equality of the actual one-step insertion ratio with a function of
two consecutive configurations in the first spatial cell. -/
def represents (X : Matrix (State n s k l) (State n s k l) ℂ)
    (F : Local (Angular.Bits n) k l) : Prop :=
  ∀ u v, ratio (Flat.layer n (period s k) (period s l)) X u v =
    F (firstCell s k l u) (firstCell s k l v)

theorem read_probe (odd : Bool) (m h p : ℕ)
    {X Y : Matrix (State n s k l) (State n s k l) ℂ}
    {F G : Local (Angular.Bits n) k l} (hX : represents X F) (hY : represents Y G) :
    let K := Flat.layer n (period s k) (period s l)
    ‖K * openPath K h (probe odd m h p (ratio K X) (ratio K Y)) * K‖ ≤
      ‖K‖ * ‖operator (origin s s (signal odd m (shot h p F G)))‖ := by
  let b := period s k
  let d := period s l
  let K := Flat.layer n b d
  have he : inspect (origin s s (signal odd m (shot h p F G))) =
      probe odd m h p (ratio K X) (ratio K Y) := by
    rw [inspect_signal]
    exact congrArg₂ (probe odd m h p)
      (funext fun u => funext fun v => (hX u v).symm)
      (funext fun u => funext fun v => (hY u v).symm)
  let f : (Fin (h+1) → State n s k l) → ℂ :=
    inspect (origin s s (signal odd m (shot h p F G)))
  change f = probe odd m h p _ _ at he
  change ‖K * openPath K h _ * K‖ ≤ _
  rw [← he]
  exact openPath_bound (transfer_pos n b d) h f

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Chess
end
