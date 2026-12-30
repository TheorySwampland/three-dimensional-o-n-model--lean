module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Predict
import Mathlib.Tactic.FieldSimp

/-! A pair of starting reports may have very different laws
on the shared data. Keep the exact posterior on the second record
and redraw the first record conditional on that same data. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw

open Finset Filter
open UniqueCFT.Report (Law)
open Trace (mass conditional joint)
open scoped Classical

namespace Experiment

variable {Ω Y B A I : Type} [Fintype Ω] {n : ℕ}
    {P : Experiment Ω (Y × B) A I n} {Q : Law Ω} {f g : Ω → ℝ}
    {x z : Ω} {y v : Y}

section Public

variable (P Q)

def report (x : Ω) := (P.start x).1
def shared (x : Ω) := (P.start x).2
def marginal (y : Y) := Trace.mass univ Q.mass P.report y

def posterior (y : Y) (w : Ω) :=
  if P.report w = y then Q.mass w / P.marginal Q y else 0

def prior (b : Y × B) (x : Ω) :=
  if P.start x = b then Q.mass x / P.massAt Q x else 0

def plain (y v : Y) (x w : Ω) := P.posterior Q v w * P.prior Q (y,P.shared w) x

def pair (y v : Y) (x w : Ω) := P.posterior Q v w * P.redraw Q (y,P.shared w) x

def Possible (y v : Y) : Prop :=
  ∀ w, P.report w = v → ∃ x, P.start x = (y,P.shared w)

end Public

omit [Fintype Ω] in
theorem possible_self (P : Experiment Ω (Y × B) A I n) (y : Y) : P.Possible y y :=
  fun x he => ⟨x,by rw [← he]; rfl⟩

theorem marginal_pos (P : Experiment Ω (Y × B) A I n) (Q : Law Ω) (x : Ω) :
    0 < P.marginal Q (P.report x) := mass_pos _ _ _

theorem posterior_nonneg (P : Experiment Ω (Y × B) A I n) (Q : Law Ω) (v : Y) (w : Ω) :
    0 ≤ P.posterior Q v w := by
  unfold posterior
  split
  · subst v
    exact (div_pos (Q.positive _) (P.marginal_pos Q w)).le
  exact le_rfl

theorem posterior_mean (P : Experiment Ω (Y × B) A I n) (Q : Law Ω) (y : Y) (f : Ω → ℝ) :
    ∑ w, P.posterior Q y w * f w =
      (∑ w with P.report w = y, Q.mass w * f w) / P.marginal Q y := by
  rw [sum_div,sum_filter]
  refine sum_congr rfl fun w _ => ?_
  by_cases h : P.report w = y <;> simp [posterior,h,div_mul_eq_mul_div]

theorem posterior_total (h : 0 < P.marginal Q v) : ∑ w, P.posterior Q v w = 1 := by
  simp only [posterior,← sum_filter,← sum_div]
  exact div_self h.ne'

theorem prior_total (P : Experiment Ω (Y × B) A I n) (Q : Law Ω) (x : Ω) :
    ∑ w, P.prior Q (P.start x) w = 1 := by
  simp only [prior,← sum_filter]
  refine Eq.trans (b := ∑ w with P.start w = P.start x, Q.mass w / P.massAt Q x)
    (sum_congr rfl fun w hw => ?_) ?_
  · exact congrArg (Q.mass w / ·) (show P.massAt Q w = P.massAt Q x by
      rw [massAt,massAt,(mem_filter.mp hw).2])
  rw [← sum_div]
  have hs : (∑ w with P.start w = P.start x, Q.mass w) = P.massAt Q x := by
    rw [massAt,Trace.mass,sum_filter,sum_filter]
    refine sum_congr rfl fun w _ => ?_
    by_cases he : P.start w = P.start x <;> simp [he]
  rw [hs,div_self (P.massAt_pos Q x).ne']

theorem redraw_eq (P : Experiment Ω (Y × B) A I n) (Q : Law Ω) (b : Y × B) (x : Ω) :
    P.redraw Q b x = P.prior Q b x * P.weight Q 0 x := by
  by_cases he : P.start x = b <;> simp [redraw,prior,he,div_mul_eq_mul_div]

theorem pair_nonneg (P : Experiment Ω (Y × B) A I n) (Q : Law Ω) (y v : Y) (x w : Ω) :
    0 ≤ P.pair Q y v x w :=
  mul_nonneg (P.posterior_nonneg Q v w) (P.redraw_nonneg Q _ x)

theorem plain_total (hp : P.Possible y v) (hv : 0 < P.marginal Q v) :
    ∑ x, ∑ w, P.plain Q y v x w = 1 := by
  rw [sum_comm]
  refine Eq.trans (sum_congr rfl fun w _ => ?_) (posterior_total hv)
  unfold plain
  rw [← mul_sum]
  by_cases h : P.report w = v
  · obtain ⟨x,hx⟩ := hp w h
    rw [← hx,P.prior_total,mul_one]
  simp [posterior,h]

variable [Fintype A]

theorem Regular.pair_right (h : P.Regular) (Q : Law Ω) (hp : P.Possible y v) (w : Ω) :
    ∑ x, P.pair Q y v x w = P.posterior Q v w := by
  unfold pair
  rw [← mul_sum]
  by_cases he : P.report w = v
  · obtain ⟨x,hx⟩ := hp w he
    rw [← hx,h.total,mul_one]
  simp [posterior,he]

theorem Regular.pair_total (h : P.Regular) (hp : P.Possible y v) (hv : 0 < P.marginal Q v) :
    ∑ x, ∑ w, P.pair Q y v x w = 1 := by
  rw [sum_comm]
  exact (sum_congr rfl fun _ _ => h.pair_right _ hp _).trans (posterior_total hv)

end Experiment

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw
end
