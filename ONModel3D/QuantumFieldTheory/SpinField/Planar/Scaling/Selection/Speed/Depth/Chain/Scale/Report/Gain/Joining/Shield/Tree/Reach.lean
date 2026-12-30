module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Sweep.Status
public import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith

/-! Finite chains of intersecting balls. The last
visit to a neighborhood gives a shorter chain avoiding it, with
the next starting center still within one step of the boundary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Tree

open Finset
open scoped Classical

structure Balls (T E : Type) where
  center : T → E
  radius : T → ℝ
  positive : ∀ i, 0 < radius i

variable {T E : Type} [MetricSpace E] {B : Balls T E} {p q : T → Prop}
    {a b : T} {z : E} {r d : ℝ}

def Touch (B : Balls T E) (a b : T) : Prop :=
  dist (B.center a) (B.center b) ≤ B.radius a + B.radius b

inductive Reach (B : Balls T E) (p : T → Prop) (a : T) : T → Prop
  | root (ha : p a) : Reach B p a a
  | step {i j} (r : Reach B p a i) (hj : p j) (ht : Touch B i j) : Reach B p a j

theorem Reach.initial (h : Reach B p a b) : p a := by
  induction h with
  | root h => exact h
  | step _ _ _ ih => exact ih

theorem Reach.finish (h : Reach B p a b) : p b := by
  cases h with
  | root h => exact h
  | step _ hj _ => exact hj

theorem Reach.mono (h : Reach B p a b) (hp : ∀ i, p i → q i) : Reach B q a b := by
  induction h with
  | root h => exact .root (hp _ h)
  | step _ hj ht ih => exact .step ih (hp _ hj) ht

theorem Reach.reverse (h : Reach B p a b) : Reach B p b a := by
  suffices ∀ c, Reach B p c b → Reach B p c a from this b (.root h.finish)
  induction h with
  | root _ => exact fun _ h => h
  | @step i j r _ ht ih =>
    intro c hc
    exact ih c (.step hc r.finish (by rwa [Touch,dist_comm,add_comm]))

theorem Reach.middle (h : Reach B p a b)
    (ha : dist z (B.center a) ≤ r + B.radius a)
    (hb : r ≤ dist z (B.center b) + B.radius b) :
    ∃ i, Reach B p i b ∧ dist z (B.center i) ≤ r + B.radius i ∧
      r ≤ dist z (B.center i) + B.radius i := by
  induction h with
  | root h => exact ⟨_,.root h,ha,hb⟩
  | @step i j _ hj ht ih =>
    by_cases hi : r ≤ dist z (B.center i) + B.radius i
    · obtain ⟨c,hc,h₁,h₂⟩ := ih hi
      exact ⟨c,.step hc hj ht,h₁,h₂⟩
    refine ⟨_,.root hj,?_,hb⟩
    unfold Touch at ht
    linarith only [hi,ht,dist_triangle z (B.center i) (B.center j)]

theorem Reach.exit (h : Reach B p a b) (hd : ∀ i, p i → B.radius i ≤ d)
    (ha : dist z (B.center a) ≤ r) (hb : r < dist z (B.center b)) :
    ∃ c, dist z (B.center c) ≤ r + 2*d ∧
      Reach B (fun i => p i ∧ r < dist z (B.center i)) c b := by
  induction h with
  | root _ => exact (hb.not_ge ha).elim
  | @step i j h hj ht ih =>
    rcases lt_or_ge r (dist z (B.center i)) with hi|hi
    · obtain ⟨c,hc,h'⟩ := ih hi
      exact ⟨c,hc,.step h' ⟨hj,hb⟩ ht⟩
    refine ⟨j,?_,.root ⟨hj,hb⟩⟩
    unfold Touch at ht
    linarith only [hi,ht,dist_triangle z (B.center i) (B.center j),hd i h.finish,hd j hj]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Tree
end
