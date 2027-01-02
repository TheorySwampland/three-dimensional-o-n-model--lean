module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Cut.Travel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Cut.Summation

/-! Move the insertion to its unique opening. At a parent without
an enclosing child it is read right there. Otherwise it is passed
to the child, leaving all siblings in the exterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Seam

open Finset Cut Network Diagram Diagram.Forest WordJet
open scoped Classical

variable {α β κ : Type} [Fintype κ] {s : Shape} {S : Scheme s α β κ}
    {a b : ℝ} {x : Data s} {E : Branch s → Program α β}

def here (C : Branch s → Prop) (p : Option (Branch s)) := ∀ j, p = some j → C j

theorem Routed.destination (h : Routed S a b x E) (hx : Valid a b x) (ha : 1 < a) (hb : a^2 < b)
    (u v : Slot α β → Direction) (C : Branch s → Prop) (h₀ : ∀ j, ¬ C (.inl j))
    (R : Option (Branch s) → Direction)
    (stop : ∀ p, here C p → (∀ i ∈ children a b x univ p, ¬ C i) →
      R p = root u v (opened S a b x E p))
    (pass : ∀ p, ∀ i ∈ children a b x univ p, C i →
      here C p ∧ R p = R (some i) ∧ ∀ j ∈ children a b x univ p, j ≠ i → ¬ C j) :
    selected S a b x E u v (fun i _ => decide (C (.inr i))) = R none := by
  let d (p) := if here C p then R p - root u v (opened S a b x E p) else 0
  let f := Seam.jump u v S a b x E C
  have off {p i} (hi : i ∈ children a b x univ p) (hc : ¬ C i) :
      f i + d (some i) = 0 := by
    have ht : ¬ here C (some i) := fun ht => hc (ht i rfl)
    rw [show f i = _ from h.jump u v ha hb C h₀ hi,ite_eq_right hc]
    simp only [d,ite_eq_right ht,add_zero]
  have step (p) : d p = ∑ i ∈ children a b x univ p, (f i + d (some i)) := by
    by_cases hp : ∀ i ∈ children a b x univ p, ¬ C i
    · rw [sum_eq_zero (fun i hi => off hi (hp i hi))]
      unfold d
      split
      · next ht => rw [stop p ht hp,sub_self]
      · rfl
    push Not at hp
    obtain ⟨i,hi,ci⟩ := hp
    obtain ⟨ht,hr,hs⟩ := pass p i hi ci
    rw [sum_eq_single_of_mem i hi (fun j hj hn => off hj (hs j hj hn)),
      show f i = _ from h.jump u v ha hb C h₀ hi,ite_eq_left ci]
    have hi' : here C (some i) := fun j e => Option.some.inj e ▸ ci
    simp only [d,ite_eq_left ht,ite_eq_left hi',hr]
    rw [add_comm,sub_add_sub_cancel]
  have hsum := sum_parent hx ha hb d f step
  have htop : here C none := fun _ e => nomatch e
  simp only [d,ite_eq_left htop,opened,behind] at hsum
  rw [root_empty,Fintype.sum_sum_type] at hsum
  simp only [f,Seam.jump,sum_const_zero,zero_add] at hsum
  exact (sub_eq_iff_eq_add'.mp hsum).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Seam
end
