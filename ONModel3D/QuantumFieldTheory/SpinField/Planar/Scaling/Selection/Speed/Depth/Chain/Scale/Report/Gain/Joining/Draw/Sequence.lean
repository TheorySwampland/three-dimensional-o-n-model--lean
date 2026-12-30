module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Experiment

/-! An ordered list of the disclosures to redraw. Its complement,
together with the exterior fine word, is shared. The full history
contains the shared observations even before the first disclosure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw

open Finset Filter Reference
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Carrier.Balance
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Trial (Joint)
open scoped Classical

structure Sequence (s R n : ℕ) where
  task : Fin n → Task s R
  injective : Function.Injective task

variable {Ω Θ U V C E : Type} {s m R R' p l L L' n : ℕ}
    {W : Tape Ω Θ U V C E s m R} {t : Θ}

def Tape.past (W : Tape Ω Θ U V C E s m R) (p : ℕ) (t : Θ) (e a : Task s R) :=
  a.1 < e.1 ∨ (a.1 = e.1 ∧ W.prior p t e a.2)

namespace Sequence

variable (r : Sequence s R n)

def doneAt (j : ℕ) (e : Task s R) : Prop :=
  ∀ i : Fin n, r.task i = e → i.val < j

def shared (e : Task s R) := r.doneAt 0 e

theorem done_task (i : Fin n) (j : ℕ) : r.doneAt j (r.task i) ↔ i.val < j :=
  ⟨fun h => h i rfl,fun h _ he => (r.injective he).symm ▸ h⟩

theorem done_iff (j : ℕ) (e : Task s R) :
    r.doneAt j e ↔ r.shared e ∨ ∃ i : Fin n, r.task i = e ∧ i.val < j := by
  constructor
  · intro h
    by_cases h' : ∃ i, r.task i = e
    · obtain ⟨i,hi⟩ := h'
      exact .inr ⟨i,hi,h i hi⟩
    exact .inl fun i hi => (h' ⟨i,hi⟩).elim
  rintro (he|⟨i,rfl,hi⟩)
  · exact fun i hi => (Nat.not_lt_zero _ (he i hi)).elim
  exact (r.done_task _ _).mpr hi

/-- On the small window the full prefix is precisely the local one. -/
def Compatible (W : Tape Ω Θ U V C E s m R) (p l : ℕ) (t : Θ) :=
  ∀ (j : Fin n) (e : Task s R), e.2.val ∈ Trace.window l (r.task j).2.val →
    (r.doneAt j.val e ↔ W.past p t (r.task j) e)

def fixed (W : Tape Ω Θ U V C E s m R) (x : Ω) : E × (Task s R → Option (Set C)) :=
  (W.extra x,fun e => if r.shared e then some (W.value e x) else none)

def process (W : Tape Ω Θ U V C E s m R) (p l : ℕ) (t : Θ) :
    Experiment Ω (Word V (8*R) × E × (Task s R → Option (Set C))) (Set C) (Set Ω) n where
  start x := (W.top x,r.fixed W x)
  mark j := W.value (r.task j)
  short j := W.key p l t (r.task j)

theorem fixed_eq {x z : Ω} :
    r.fixed W x = r.fixed W z ↔ W.extra x = W.extra z ∧
      ∀ e, r.shared e → W.value e x = W.value e z := by
  constructor
  · intro h
    refine ⟨congrArg Prod.fst h,fun e he => ?_⟩
    have hx := congrFun (congrArg Prod.snd h) e
    simpa only [fixed,ite_eq_left he,Option.some.injEq] using hx
  rintro ⟨h,f⟩
  refine Prod.ext h (funext fun e => ?_)
  by_cases he : r.shared e
  · simp only [fixed,ite_eq_left he,f e he]
  simp only [fixed,ite_eq_right he]

theorem key_eq {x z : Ω} {i : ℕ} : (r.process W p l t).key i x = (r.process W p l t).key i z ↔
    W.top x = W.top z ∧ W.extra x = W.extra z ∧
      ∀ e, r.doneAt i e → W.value e x = W.value e z := by
  rw [Experiment.key_eq]
  constructor
  · rintro ⟨h,f⟩
    obtain ⟨he,hg⟩ := r.fixed_eq.mp (show r.fixed W x = r.fixed W z from congrArg Prod.snd h)
    refine ⟨congrArg Prod.fst h,he,fun e ha => ?_⟩
    rcases (r.done_iff _ _).mp ha with hs|⟨j,rfl,hj⟩
    · exact hg _ hs
    exact f j hj
  rintro ⟨h,he,hg⟩
  refine ⟨Prod.ext h (r.fixed_eq.mpr ⟨he,fun e a =>
    hg e ((r.done_iff _ _).mpr (.inl a))⟩),?_⟩
  exact fun j hj => hg _ ((r.done_task _ _).mpr hj)

end Sequence

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw
end
