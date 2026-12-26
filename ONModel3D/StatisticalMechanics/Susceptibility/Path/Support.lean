module

public import ONModel3D.StatisticalMechanics.Susceptibility.Path.Graph

/-! The recorded walk has the correct divergence. Consequently all
nonzero coefficients define routes, with no choice of a walk ordering. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Path

open scoped ENNReal
open Weight
open Stiffness.Spectator (unit)

variable {N : ℕ+} {V E : Type} [Fintype E] [DecidableEq V] {D : ℝ} (A : Frame N V E D)

def signed (m : Record V E) (e : E) : ℝ := (m.2 (e, true) : ℝ) - m.2 (e, false)

def unsigned (m : Record V E) (e : E) : ℝ := (m.2 (e, true) : ℝ) + m.2 (e, false)

def Follows (x y : V) (m : Record V E) : Prop :=
  ∀ f : V → ℝ, ∑ e, signed m e * (f (A.v e) - f (A.u e)) = f y - f x

theorem follows_empty (m : V → ℕ) (x : V) : Follows A x x (m, 0) := by
  intro f
  simp [signed]

theorem follows_join {x y z : V} {m n : Record V E}
    (hm : Follows A x y m) (hn : Follows A y z n) : Follows A x z (m + n) := by
  intro f
  have hs (e : E) : signed (m + n) e = signed m e + signed n e := by
    simp only [signed, Prod.snd_add, Pi.add_apply, Nat.cast_add]
    ring
  simp only [hs, add_mul, Finset.sum_add_distrib, hm f, hn f]
  ring

variable [DecidableEq E]

theorem follows_step (d : Arc E) : Follows A (origin A d) (dest A d) (0, unit d) := by
  intro f
  refine (Finset.sum_eq_single d.1 ?_ ?_).trans ?_
  · intro e _ he
    rcases d with ⟨d, b⟩
    change e ≠ d at he
    simp [signed, unit, he]
  · simp
  · rcases d with ⟨d, _ | _⟩ <;>
      simp [signed, unit, origin, dest, Stiffness.Spectator.source, Stiffness.Spectator.target]

variable [Fintype V]

theorem tracked_support (x y : V) : (tracked A x y).Supported (Follows A x y) := by
  apply support_series
  intro n
  induction n generalizing x with
  | zero =>
    rw [Chain.exactLength]
    by_cases hx : x = y
    · subst x
      rw [ite_eq_left rfl, mul_one]
      exact (support_point (follows_empty A (unit y) y)).scale _
    · rw [ite_eq_right hx, mul_zero]
      exact support_zero
  | succ n ih =>
    rw [Chain.exactLength, Chain.next]
    refine ((support_point (follows_empty A (unit x) x)).scale _).mul
      (S := Follows A x y) (support_sum _ ?_) (fun _ _ => follows_join A)
    intro d
    split_ifs with hd
    · subst x
      exact ((support_point (follows_step A d)).scale _).mul (ih _) (fun _ _ => follows_join A)
    · exact support_zero

/-- A countable residue consisting of the two endpoints and the count records. -/
abbrev Index := {p : V × V × Record V E // Follows A p.1 p.2.1 p.2.2}

omit [Fintype V] [DecidableEq E] [Fintype E] [DecidableEq V] in
theorem signed_le (m : Record V E) (e : E) : |signed m e| ≤ unsigned m e :=
  (abs_sub _ _).trans_eq (by simp [unsigned])

def route (p : Index A) : Route A.u A.v where
  start := p.val.1
  stop := p.val.2.1
  flow := signed p.val.2.2
  count := unsigned p.val.2.2
  flow_abs_le_count := signed_le _
  gradient := p.property

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Path
end
