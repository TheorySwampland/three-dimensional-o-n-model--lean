module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Local
import Mathlib.Tactic.Ring

/-! A tilted conditional mean reads only the prescribed part
of the initial record, provided that every dependency was retained. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw

open Finset Filter
open UniqueCFT.Report (Law)
open Trace (mass conditional joint)
open scoped Classical

namespace Experiment

variable {Ω B A I : Type} [Fintype Ω] [Fintype A] {n : ℕ}
    {P : Experiment Ω B A I n} {Q : Law Ω} {f g : Ω → ℝ}

variable {r : B → B → Prop} {D : Fin n → Prop}

theorem Regular.backward (h : P.Regular) (Q : Law Ω) (hr : ∀ b, r b b)
    (hd : P.Closed r D) (hf : P.Local r D n f) (i : ℕ) (hi : i ≤ n) :
    ∃ g : Ω → ℝ, P.Known i g ∧ P.Local r D i g ∧ ∀ a : Ω → ℝ, P.Known i a →
      Q.mean (fun x => a x * (P.weight Q i x * f x)) = Q.mean (fun x => a x * g x) := by
  induction hi using Nat.decreasingInduction with
  | self =>
    refine ⟨f,fun _ _ e => congrArg f (h.finish e),hf,fun a _ => ?_⟩
    simp [weight,tail_last]
  | of_succ i hi ih =>
    obtain ⟨g,hg,hl,hm⟩ := ih
    let j : Fin n := ⟨i,hi⟩
    refine ⟨P.step Q j g,h.known_step Q j g,h.step_local Q (i := j) hr hd hg hl,?_⟩
    intro a ha
    have ht : P.Known (i+1) (fun x => a x * P.ratio Q j x) :=
      fun x z e => congrArg₂ (· * ·) (ha.mono (Nat.le_succ i) x z e) (h.known_ratio Q j x z e)
    refine Eq.trans ?_ ((hm _ ht).trans (Eq.trans ?_ (h.weighted Q (j := j) ha hg)))
    · refine congrArg Q.mean (funext fun x => ?_)
      rw [weight_step P Q j]
      simp only [j,mul_assoc]
    exact congrArg Q.mean (funext fun _ => mul_assoc _ _ _)

def massAt (P : Experiment Ω B A I n) (Q : Law Ω) (x : Ω) :=
  Trace.mass univ Q.mass P.start (P.start x)

omit [Fintype A] in
theorem massAt_pos (P : Experiment Ω B A I n) (Q : Law Ω) (x : Ω) :
    0 < P.massAt Q x := mass_pos _ _ _

def redraw (P : Experiment Ω B A I n) (Q : Law Ω) (b : B) (x : Ω) :=
  if P.start x = b then Q.mass x * P.weight Q 0 x / P.massAt Q x else 0

omit [Fintype A] in
theorem redraw_nonneg (P : Experiment Ω B A I n) (Q : Law Ω) (b : B) (x : Ω) :
    0 ≤ P.redraw Q b x := by
  unfold redraw
  split
  · exact (div_pos (mul_pos (Q.positive _) (P.weight_pos Q _ _)) (P.massAt_pos Q _)).le
  exact le_rfl

omit [Fintype A] in
private theorem integrate {g : Ω → ℝ} {x : Ω} (hg : P.Known 0 g)
    (hh : ∀ a : Ω → ℝ, P.Known 0 a →
      Q.mean (fun w => a w * (P.weight Q 0 w * f w)) = Q.mean (fun w => a w * g w)) :
    ∑ w, P.redraw Q (P.start x) w * f w = g x := by
  let a (w : Ω) : ℝ := if P.start w = P.start x then 1 else 0
  have ha : P.Known 0 a := fun w z e => by unfold a; rw [(P.key_eq.mp e).1]
  have hw : Q.mean (fun w => a w*g w) = P.massAt Q x*g x := by
    unfold Law.mean massAt Trace.mass
    rw [sum_filter,sum_mul]
    refine sum_congr rfl fun w _ => ?_
    by_cases he : P.start w = P.start x
    · have hk : P.key 0 w = P.key 0 x := by rw [P.key_eq]; simp [he]
      dsimp only
      rw [show a w = 1 from ite_eq_left he,ite_eq_left he,one_mul,hg w x hk]
    simp [a,he]
  apply mul_left_cancel₀ (P.massAt_pos Q x).ne'
  rw [← hw,← hh a ha,mul_sum]
  refine sum_congr rfl fun w _ => ?_
  by_cases he : P.start w = P.start x
  · dsimp only
    rw [redraw,ite_eq_left he,show P.massAt Q w = P.massAt Q x by rw [massAt,massAt,he],
      ← mul_assoc,mul_div_cancel₀ _ (P.massAt_pos Q x).ne',show a w = 1 from ite_eq_left he,
      one_mul,mul_assoc]
  simp [a,redraw,he]

theorem Regular.total (h : P.Regular) (Q : Law Ω) (x : Ω) :
    ∑ w, P.redraw Q (P.start x) w = 1 := by
  have hx := integrate (P := P) (Q := Q) (x := x) (f := fun _ => 1)
    (g := fun _ => 1) (fun _ _ _ => rfl)
    (fun a ha => by simpa only [mul_one] using h.normalize Q (Nat.zero_le n) a ha)
  simpa only [mul_one] using hx

theorem Regular.local_mean (h : P.Regular) (Q : Law Ω) (hr : ∀ b, r b b)
    (hd : P.Closed r D) (hf : P.Local r D n f) {x z : Ω} (h₀ : r (P.start x) (P.start z)) :
    ∑ w, P.redraw Q (P.start x) w * f w = ∑ w, P.redraw Q (P.start z) w * f w := by
  obtain ⟨g,hg,hl,hm⟩ := h.backward Q hr hd hf 0 (Nat.zero_le _)
  rw [integrate hg hm,integrate hg hm]
  exact hl _ _ ⟨h₀,fun _ he => (Nat.not_lt_zero _ he).elim⟩

end Experiment

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw
end
