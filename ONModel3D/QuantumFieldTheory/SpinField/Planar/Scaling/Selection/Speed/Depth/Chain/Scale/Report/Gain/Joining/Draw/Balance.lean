module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Pair
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Interchange the two records while keeping the shared data.
The ratio of their initial probabilities compensates exactly for
the change of conditional law on those data. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw

open Finset Filter
open UniqueCFT.Report (Law)
open Trace (conditional joint)
open scoped Classical

namespace Experiment

variable {Ω Y B A I : Type} [Fintype Ω] {n : ℕ}
    {P : Experiment Ω (Y × B) A I n} {Q : Law Ω} {f g : Ω → ℝ}
    {x z : Ω} {y v : Y}

theorem pair_eq (P : Experiment Ω (Y × B) A I n) (Q : Law Ω) (y v : Y) (x z : Ω) :
    P.pair Q y v x z = P.plain Q y v x z * P.weight Q 0 x := by
  rw [pair,plain,redraw_eq,mul_assoc]

theorem support_plain (h : P.plain Q y v x z ≠ 0) :
    P.report x = y ∧ P.report z = v ∧ P.shared x = P.shared z := by
  have he : P.report z = v := by
    by_contra hh
    exact h (by rw [plain,posterior,ite_eq_right hh,zero_mul])
  have hf : P.start x = (y,P.shared z) := by
    by_contra hh
    exact h (by rw [plain,prior,ite_eq_right hh,mul_zero])
  have h₁ := congrArg Prod.fst hf
  have h₂ := congrArg Prod.snd hf
  exact ⟨h₁,he,h₂⟩

theorem support (h : P.pair Q y v x z ≠ 0) :
    P.report x = y ∧ P.report z = v ∧ P.shared x = P.shared z := by
  rw [pair_eq] at h
  exact support_plain (left_ne_zero_of_mul h)

private theorem plain_swap (P : Experiment Ω (Y × B) A I n) (Q : Law Ω) (y : Y) (x z : Ω) :
    P.plain Q y y x z = P.plain Q y y z x := by
  by_cases he : P.report x = y ∧ P.report z = y ∧ P.shared x = P.shared z
  · obtain ⟨hx,hz,h⟩ := he
    have hx' : P.start x = (y,P.shared z) := Prod.ext hx h
    have hz' : P.start z = (y,P.shared x) := Prod.ext hz h.symm
    have hs : P.start x = P.start z := Prod.ext (hx.trans hz.symm) h
    have hm : P.massAt Q x = P.massAt Q z := by rw [massAt,massAt,hs]
    rw [plain,plain,posterior,posterior,prior,prior,ite_eq_left hx,ite_eq_left hz,ite_eq_left hx',
      ite_eq_left hz',hm]
    ring
  have hz : P.plain Q y y x z = 0 := by
    by_contra hn
    exact he (support_plain hn)
  rw [hz]
  by_contra hn
  obtain ⟨h₁,h₂,h₃⟩ := support_plain (Ne.symm hn)
  exact he ⟨h₂,h₁,h₃.symm⟩

theorem pair_self (P : Experiment Ω (Y × B) A I n) (Q : Law Ω) (y : Y) (x : Ω) :
    ∑ z, P.pair Q y y x z = P.posterior Q y x * P.weight Q 0 x := by
  simp_rw [pair_eq,plain_swap P Q y x,plain]
  rw [← sum_mul,← mul_sum]
  by_cases hx : P.report x = y
  · rw [← hx]
    change P.posterior Q (P.report x) x * (∑ z, P.prior Q (P.start x) z) * _ = _
    rw [prior_total,mul_one]
  simp [posterior,hx]

def correction (P : Experiment Ω (Y × B) A I n) (Q : Law Ω) (y v : Y) (x z : Ω) :=
  (P.massAt Q x/P.massAt Q z)/(P.marginal Q y/P.marginal Q v)/P.weight Q 0 x

theorem balance (hy : 0 < P.marginal Q y) (hv : 0 < P.marginal Q v) (x z : Ω) :
    P.pair Q y v x z * P.correction Q y v x z = P.plain Q v y z x := by
  by_cases he : P.report x = y ∧ P.report z = v ∧ P.shared x = P.shared z
  · obtain ⟨hx,hz,h⟩ := he
    have hx' : P.start x = (y,P.shared z) := Prod.ext hx h
    have hz' : P.start z = (v,P.shared x) := Prod.ext hz h.symm
    rw [pair_eq,plain,plain,posterior,posterior,prior,prior,ite_eq_left hx,ite_eq_left hz,
      ite_eq_left hx',ite_eq_left hz',correction]
    field_simp [(P.massAt_pos Q x).ne',(P.massAt_pos Q z).ne',(P.weight_pos Q 0 x).ne']
  have hz : P.pair Q y v x z = 0 := by
    by_contra hn
    exact he (support hn)
  rw [hz,zero_mul]
  by_contra hn
  obtain ⟨h₁,h₂,h₃⟩ := support_plain (Ne.symm hn)
  exact he ⟨h₂,h₁,h₃.symm⟩

end Experiment

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw
end
