module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Variation.Range
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Flow.Axis

/-!
# Independent motions on a fixed list of scalar channels

A local parameter acts at one position in both spin coordinates.
A common parameter acts on the entire list. The continuous versions of
the fixed signals give the constant paths on unaffected channels.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain

open QFTInfra.Foundation Matrix

open MeasureTheory
namespace Variation


open Critical NonGaussian

structure Layout (I : Type) where
  entry : I × Fin 2 → Channel
  template : I × Fin 2 → Option (Grid.Window × ℝ)
  length : ∀ u, 0 < (entry u).length

variable {I : Type} {P : Plan} {M : ℝ} {L j : ℕ}

namespace Plan

abbrev tuned (P : Plan) (a : Option (Grid.Window × ℝ)) : Plan :=
  let t := a.getD (P.window, P.k)
  {P with window := t.1, k := t.2}

theorem tuned_none (P : Plan) : P.tuned none = P := rfl

def still (P : Plan) (X : Observable) (hX : Continuous X) : Flow.Curve P.law :=
  Flow.Curve.fixed (X := X) ⟨hX.measurable, fun n =>
    (hX.abs.pow n).integrable_of_hasCompactSupport (.of_compactSpace _)⟩

theorem still_moderate {X : Observable} (hX : Continuous X) (t : ℝ)
    (hm : Flow.Modest P.law L X) : Flow.Moderate (P.still X hX) L t :=
  ⟨hm, Flow.Modest.zero _ _, Flow.Modest.zero _ _⟩

theorem continuous_signal (P : Plan) (C : Channel) : Continuous (P.signal C) :=
  Signal.continuous_field _ _ _

theorem continuous_first (P : Plan) (C : Channel) (a : Label) : Continuous (P.first C a) :=
  Signal.continuous_field _ _ _

theorem continuous_second (P : Plan) (C : Channel) (a b : Label) : Continuous (P.second C a b) :=
  Signal.continuous_field _ _ _

end Plan

namespace Layout

variable (S : Layout I) (P : Plan)

def Fits (M : ℝ) (j : ℕ) : Prop := ∀ u, P.Fits (S.entry u) M j

open scoped Classical in
def shift (i : I) (a : Label) (t : ℝ) : Layout I where
  template := S.template
  entry u := if u.1 = i then (S.entry u).shift a t else S.entry u
  length u := by split <;> exact S.length u

theorem shift_at {u : I × Fin 2} {i : I} (hu : u.1 = i) (a : Label) (t : ℝ) :
    (S.shift i a t).entry u = (S.entry u).shift a t := by simp [shift, hu]

theorem shift_other {u : I × Fin 2} {i : I} (hu : u.1 ≠ i) (a : Label) (t : ℝ) :
    (S.shift i a t).entry u = S.entry u := by simp [shift, hu]

theorem Fits.shift {S : Layout I} {P : Plan} (h : S.Fits P M j) (i : I) (a : Label)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : (S.shift i a t).Fits P M (j + 1) := by
  intro u
  by_cases hu : u.1 = i
  · rw [S.shift_at hu]
    exact (h u).shift a ht
  rw [S.shift_other hu]
  exact (h u).mono (Nat.le_succ _)

open scoped Classical in
def path (i : I) (b : Label) (u : I × Fin 2) : Flow.Curve P.law :=
  if u.1 = i then (P.tuned (S.template u)).signalPath (S.entry u) b
  else P.still ((P.tuned (S.template u)).signal (S.entry u)) ((P.tuned (S.template u)).continuous_signal _)

open scoped Classical in
def moving (i : I) (a b : Label) (u : I × Fin 2) : Flow.Curve P.law :=
  if u.1 = i then (P.tuned (S.template u)).firstPath (S.entry u) a b
  else P.still ((P.tuned (S.template u)).first (S.entry u) a) ((P.tuned (S.template u)).continuous_first _ a)

open scoped Classical in
def rowVelocity (i : I) (b : Label) (u : I × Fin 2) : Flow.Curve P.law :=
  if u.1 = i then P.still ((P.tuned (S.template u)).first (S.entry u) b) ((P.tuned (S.template u)).continuous_first _ b)
  else P.still 0 continuous_const

open scoped Classical in
def rowRate (i : I) (a b : Label) (u : I × Fin 2) : Flow.Curve P.law :=
  if u.1 = i then P.still ((P.tuned (S.template u)).second (S.entry u) a b) ((P.tuned (S.template u)).continuous_second _ a b)
  else P.still 0 continuous_const

theorem path_val (i : I) (b : Label) (t : ℝ) (u : I × Fin 2) :
    (S.path P i b u).val t = (P.tuned (S.template u)).signal ((S.shift i b t).entry u) := by
  rw [path]
  split
  · rename_i hu
    rw [S.shift_at hu, (P.tuned (S.template u)).signalPath_val (S.length u)]
  rename_i hu
  rw [S.shift_other hu]
  rfl

theorem moving_val (i : I) (a b : Label) (t : ℝ) (u : I × Fin 2) :
    (S.moving P i a b u).val t = (P.tuned (S.template u)).first ((S.shift i b t).entry u) a := by
  rw [moving]
  split
  · rename_i hu
    rw [S.shift_at hu, (P.tuned (S.template u)).firstPath_val (S.length u)]
  rename_i hu
  rw [S.shift_other hu]
  rfl

theorem path_zero (i : I) (b : Label) (u : I × Fin 2) :
    (S.path P i b u).val 0 = (P.tuned (S.template u)).signal (S.entry u) := by
  rw [path_val]
  simp [shift, Channel.shift_zero]

theorem moving_zero (i : I) (a b : Label) (u : I × Fin 2) :
    (S.moving P i a b u).val 0 = (P.tuned (S.template u)).first (S.entry u) a := by
  rw [moving_val]
  simp [shift, Channel.shift_zero]

theorem path_vel (i : I) (b : Label) (u : I × Fin 2) :
    (S.path P i b u).vel 0 = (S.rowVelocity P i b u).val 0 := by
  rw [path, rowVelocity]
  split
  · rw [(P.tuned (S.template u)).signalPath_vel (S.length u), Channel.shift_zero]
    rfl
  rfl

theorem moving_vel (i : I) (a b : Label) (u : I × Fin 2) :
    (S.moving P i a b u).vel 0 = (S.rowRate P i a b u).val 0 := by
  rw [moving, rowRate]
  split
  · rw [(P.tuned (S.template u)).firstPath_vel (S.length u), Channel.shift_zero]
    rfl
  rfl

def row (i : I) (a b : Label) : Flow.Row I P.law where
  sensors := S.path P i b
  common := S.moving P i a b
  move x u := (P.tuned (S.template u)).signalPath ((S.shift i b x).entry u) a
  base x := by
    funext u
    change ((P.tuned (S.template u)).signalPath ((S.shift i b x).entry u) a).val 0 = (S.path P i b u).val x
    rw [(P.tuned (S.template u)).signalPath_val ((S.shift i b x).length u), Channel.shift_zero, path_val]
  speed x := by
    funext u
    change ((P.tuned (S.template u)).signalPath ((S.shift i b x).entry u) a).vel 0 = (S.moving P i a b u).val x
    rw [(P.tuned (S.template u)).signalPath_vel ((S.shift i b x).length u), Channel.shift_zero, moving_val]

theorem shifted_velocity (i k : I) (hik : i ≠ k) (b c : Label) (t : ℝ) (u : I × Fin 2) :
    ((S.shift k c t).path P i b u).vel 0 = (S.rowVelocity P i b u).val t := by
  rw [path_vel]
  by_cases hu : u.1 = i
  · have hk : u.1 ≠ k := by rw [hu]; exact hik
    simp only [rowVelocity, hu, ↓reduceIte, S.shift_other hk]
    rfl
  simp only [rowVelocity, hu, ↓reduceIte]
  rfl

theorem shifted_rate (i k : I) (hik : i ≠ k) (a b c : Label) (t : ℝ) (u : I × Fin 2) :
    ((S.shift k c t).moving P i a b u).vel 0 = (S.rowRate P i a b u).val t := by
  rw [moving_vel]
  by_cases hu : u.1 = i
  · have hk : u.1 ≠ k := by rw [hu]; exact hik
    simp only [rowRate, hu, ↓reduceIte, S.shift_other hk]
    rfl
  simp only [rowRate, hu, ↓reduceIte]
  rfl

def column (i k : I) (hik : i ≠ k) (a b c : Label) : Flow.Column I P.law where
  inner t := (S.shift k c t).row P i a b
  sensors := S.path P k c
  common := S.moving P k a c
  row := S.rowVelocity P i b
  cross := S.rowRate P i a b
  base t := funext fun u => ((S.shift k c t).path_zero P i b u).trans (S.path_val P k c t u).symm
  all t := funext fun u => ((S.shift k c t).moving_zero P i a b u).trans
    (S.moving_val P k a c t u).symm
  speed t := funext fun u => S.shifted_velocity P i k hik b c t u
  mixed t := funext fun u => S.shifted_rate P i k hik a b c t u

end Layout

end Variation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
