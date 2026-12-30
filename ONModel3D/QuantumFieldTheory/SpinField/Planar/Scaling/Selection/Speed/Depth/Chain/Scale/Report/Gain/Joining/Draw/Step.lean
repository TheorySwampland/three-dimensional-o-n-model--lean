module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Conditional
import Mathlib.Tactic.Ring

/-! An exact change of density for one local disclosure.
The conditional expectation below retains the entire sequence
of prior observations in its evaluation argument. -/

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

def value (P : Experiment Ω B A I n) (j : Fin n) (f : Ω → ℝ)
    (a : (Key B A n × I) × A) : ℝ :=
  if h : ∃ x, joint (P.full j) (P.mark j) x = a then f h.choose else 0

def step (P : Experiment Ω B A I n) (Q : Law Ω) (j : Fin n)
    (f : Ω → ℝ) (x : Ω) :=
  ∑ b, P.localRate Q j x b * P.value j f (P.full j x,b)

variable {j : Fin n}

omit [Fintype A] in
theorem Regular.value_eq (h : P.Regular) (hf : P.Known (j.val+1) f) (x : Ω) :
    P.value j f (joint (P.full j) (P.mark j) x) = f x := by
  have he : ∃ w, joint (P.full j) (P.mark j) w = joint (P.full j) (P.mark j) x := ⟨x,rfl⟩
  rw [value,dite_eq_left he]
  exact hf _ _ (h.next.mp he.choose_spec)

omit [Fintype A] in
theorem Regular.realize (h : P.Regular) (hf : P.Known (j.val+1) f)
    {x : Ω} {b : A} (hb : P.localRate Q j x b ≠ 0) :
    ∃ w, P.key j.val w = P.key j.val x ∧ P.mark j w = b ∧
      P.value j f (P.full j x,b) = f w := by
  obtain ⟨w,hw,he⟩ := h.branch hb
  refine ⟨w,h.full_eq.mp hw,he,?_⟩
  rw [← hw,← he]
  exact h.value_eq hf w

theorem Regular.known_step (h : P.Regular) (Q : Law Ω) (j : Fin n) (f : Ω → ℝ) :
    P.Known j.val (P.step Q j f) := by
  intro x z he
  simp only [step,localRate,h.restrict _ _ _ he,h.full_eq.mpr he]

theorem Regular.step_fixed (h : P.Regular) (Q : Law Ω) (hf : P.Known j.val f) (x : Ω) :
    P.step Q j f x = f x := by
  have hf' : P.Known (j.val+1) f := fun _ _ he => hf _ _ (P.key_succ.mp he).1
  refine Eq.trans ?_ (show (∑ b, P.localRate Q j x b) * f x = _ by rw [local_total,one_mul])
  rw [sum_mul]
  refine sum_congr rfl fun b _ => ?_
  by_cases hb : P.localRate Q j x b = 0
  · rw [hb,zero_mul,zero_mul]
  obtain ⟨w,hw,_,he⟩ := h.realize hf' hb
  rw [he,hf w x hw]

theorem Regular.moment (h : P.Regular) (Q : Law Ω) (hf : P.Known (j.val+1) f) :
    Q.mean (fun x => P.ratio Q j x * f x) = Q.mean (P.step Q j f) := by
  let φ (a : (Key B A n × I) × A) :=
    (conditional univ Q.mass (P.short j) (P.mark j) a.1.2 a.2 /
      conditional univ Q.mass (P.full j) (P.mark j) a.1 a.2) * P.value j f a
  have hc := Trace.condition_mean (S := univ) (p := Q.mass) (fun x _ => Q.positive x)
    (P.full j) (P.mark j) φ
  refine Eq.trans ?_ (hc.symm.trans ?_)
  · refine sum_congr rfl fun x _ => ?_
    unfold φ
    rw [h.value_eq hf]
    rfl
  refine sum_congr rfl fun x _ => congrArg (Q.mass x * ·) (sum_congr rfl fun b _ => ?_)
  change P.rate Q j x b * ((P.localRate Q j x b / P.rate Q j x b) *
    P.value j f (P.full j x,b)) = _
  rw [← mul_assoc,h.cancel]

theorem Regular.weighted (h : P.Regular) (Q : Law Ω) (hg : P.Known j.val g)
    (hf : P.Known (j.val+1) f) :
    Q.mean (fun x => g x * (P.ratio Q j x * f x)) =
      Q.mean (fun x => g x * P.step Q j f x) := by
  have hx : P.Known (j.val+1) (fun x => g x * f x) :=
    fun _ _ he => congrArg₂ (· * ·) (hg _ _ (P.key_succ.mp he).1) (hf _ _ he)
  refine Eq.trans ?_ ((h.moment Q hx).trans ?_)
  · exact congrArg Q.mean (funext fun _ => mul_left_comm _ _ _)
  refine congrArg Q.mean (funext fun x => ?_)
  rw [step,step,mul_sum]
  refine sum_congr rfl fun b _ => ?_
  by_cases hb : P.localRate Q j x b = 0
  · simp [hb]
  obtain ⟨w,hw,hw₁,he⟩ := h.realize hf hb
  obtain ⟨u,hu,hu',he'⟩ := h.realize hx hb
  have hw' : P.key (j.val+1) u = P.key (j.val+1) w := by
    apply P.key_succ.mpr
    exact ⟨hu.trans hw.symm,hu'.trans hw₁.symm⟩
  rw [he,he',hg _ _ hu,hf _ _ hw',mul_left_comm]

end Experiment

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw
end
