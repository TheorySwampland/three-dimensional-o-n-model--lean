module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Prefix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Pair

/-! Splice entire cells on the region where the coarse letters may
differ. Sharing all other grades and the exterior word is compatible
with either initial report. -/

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

variable {Ω Θ U V C E : Type} {s m R R' p l L L' n : ℕ}
    {W : Tape Ω Θ U V C E s m R} {t : Θ}
variable {r : Sequence s R n}

theorem Tape.Complete.splice (h : W.Complete) (x z : Ω) (S : Finset (Cell R)) :
    ∃ y, W.extra y = W.extra z ∧ ∀ i, W.cell i y = if i ∈ S then W.cell i x else W.cell i z := by
  induction S using Finset.induction_on with
  | empty => exact ⟨z,rfl,fun i => by simp⟩
  | @insert i S _ ih =>
    obtain ⟨u,hu,he⟩ := ih
    obtain ⟨y,hy,h₁,h₂⟩ := h.patch u x i
    refine ⟨y,hy.trans hu,fun j => ?_⟩
    by_cases hj : j = i
    · subst j
      rw [h₁,ite_eq_left (mem_insert_self _ _)]
    rw [h₂ j hj,he]
    simp only [mem_insert,hj,false_or]

namespace Tape.Presents

variable [Fintype Ω] [Fintype Θ] [Nonempty U]
    [MeasurableSpace U] [MeasurableSpace V] {J : Joint Ω Θ U V R' R}
    {u : Letters U} {v : Letters V} {F : ∀ k, Word U k → ℝ} {κ D : ℝ}
    (h : W.Presents J u v F p l L' L κ D)

include h

theorem marginal (r : Sequence s R n) (t : Θ) (y : Word V (8*R)) :
    (r.process W p l t).marginal J.Q y = entries v (box (8*R)) y := by
  have ht : (r.process W p l t).report = J.Y := h.top.symm
  rw [← h.exact.coarse y,Experiment.marginal,Trace.mass,ht,sum_filter,sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : J.Y x = y
  · rw [ite_eq_left hx,ite_eq_left hx]
  rw [ite_eq_right hx,ite_eq_right hx]

theorem posterior (r : Sequence s R n) (t : Θ) (y : Word V (8*R)) (f : Ω → ℝ) :
    ∑ z, (r.process W p l t).posterior J.Q y z * f z = J.posterior v y f := by
  have ht : (r.process W p l t).report = J.Y := h.top.symm
  rw [Experiment.posterior_mean,h.marginal,Trial.Joint.posterior,ht,sum_filter,sum_filter]
  refine congrArg (· / entries v (box (8*R)) y) (sum_congr rfl fun x _ => ?_)
  by_cases hx : J.Y x = y
  · rw [ite_eq_left hx,ite_eq_left hx]
  rw [ite_eq_right hx,ite_eq_right hx]

theorem reaches (y : Word V (8*R)) : ∃ x, W.top x = y := by
  by_contra hn
  have he := h.exact.coarse y
  rw [h.top] at he
  refine (h.positive y).ne' (he.symm.trans (sum_eq_zero ?_))
  exact fun x hx => (hn ⟨x,(mem_filter.mp hx).2⟩).elim

theorem possible [Nonempty V]
    (hs : ∀ e : Task s R, e.2.val ∈ box (2*R) → ¬ r.shared e)
    {y y' : Word V (8*R)} (hm : Trial.Matches y y') :
    (r.process W p l t).Possible y y' := by
  intro z hz
  change W.top z = y' at hz
  obtain ⟨x,hx⟩ := h.reaches y
  let S := univ.filter fun i : Cell R => i.val ∈ box (2*R)
  obtain ⟨w,hw,he⟩ := h.complete.splice x z S
  refine ⟨w,Prod.ext (show W.top w = y from ?_) (r.fixed_eq.mpr ⟨hw,?_⟩)⟩
  · funext i
    change W.letter (W.cell i w) = y i
    rw [he]
    by_cases hi : i ∈ S
    · rw [ite_eq_left hi]
      exact congrFun hx i
    rw [ite_eq_right hi]
    have ht := hm i.val (fun hu => hi (mem_filter.mpr ⟨mem_univ _,hu⟩))
    rw [Carrier.extend,Carrier.extend,dite_eq_left i.property,dite_eq_left i.property] at ht
    exact (congrFun hz i).trans ht.symm
  intro e ho
  have ht : e.2 ∉ S := fun hi => hs e (mem_filter.mp hi).2 ho
  exact congrArg (W.grade e.1) ((he e.2).trans (ite_eq_right ht))

end Tape.Presents

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw
end
