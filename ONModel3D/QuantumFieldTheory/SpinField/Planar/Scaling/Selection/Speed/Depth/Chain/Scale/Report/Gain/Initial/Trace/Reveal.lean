module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Append
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Prediction

/-! Extend a history using the exact conditional laws of a finite table. A smaller part of the old view suffices for the local transition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace

open Finset Meet Meet.Sparse
open scoped Classical

variable {A Y Z : Type} [Fintype A] {H : History} {D : Pair}
    {f : D.Ω → Y} {a : D.Ω → A}

/-- The old view can be read on every path, and the new letter is unrestricted. -/
structure Reveal (H : History) (D : Pair) (f : D.Ω → Y) (a : D.Ω → A) where
  output : H.law.Ω → Y
  realizes : Realizes H.law D output f
  positive : Positive D
  fresh : Fresh D.atoms f a

namespace Reveal

variable (r : Reveal H D f a)

def left : Row H.law.atoms A where
  prob z := conditional D.atoms D.p f a (r.output z.1) z.2
  positive x hx := conditional_pos r.positive.1 r.fresh (r.realizes.maps x hx)
  total x hx := conditional_total r.positive.1 (r.realizes.maps x hx) a

def right : Row H.law.atoms A where
  prob z := conditional D.atoms D.q f a (r.output z.1) z.2
  positive x hx := conditional_pos r.positive.2 r.fresh (r.realizes.maps x hx)
  total x hx := conditional_total r.positive.2 (r.realizes.maps x hx) a

def next (z : H.law.Ω × A) := (r.output z.1,z.2)

private abbrev viewAux {X B : Type} (S : Finset X) (u : X → B) := S.image u

private theorem image_of_value {X B : Type} {S : Finset X} {u : X → B}
    {x : X} {b : B} (hx : x ∈ S) (he : u x = b) : b ∈ viewAux S u :=
  mem_image.mpr ⟨x,hx,he⟩

omit [Fintype A] in
private theorem image_joint {X : Type} {S : Finset X} {u : X → Y} {v : X → A}
    (h : Fresh S u v) {y : Y} (hy : y ∈ S.image u) (b : A) :
    (y,b) ∈ (viewAux S (joint u v)) := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  obtain ⟨z,hz,he,hb⟩ := h x hx b
  exact image_of_value hz (Prod.ext he hb)

theorem advances : Realizes (extend H.law r.left r.right) D r.next (joint f a) where
  maps z hz := image_joint r.fresh (r.realizes.maps z.1 (mem_product.mp hz).1) z.2
  left φ := by
    change (∑ z ∈ H.law.atoms ×ˢ (univ : Finset A),
      H.law.p z.1 * r.left.prob z * φ (r.next z)) = _
    rw [sum_product]
    simp only [mul_assoc,← mul_sum]
    exact (r.realizes.left (fun y => ∑ b, conditional D.atoms D.p f a y b * φ (y,b))).trans
      (condition_mean r.positive.1 f a φ)
  right φ := by
    change (∑ z ∈ H.law.atoms ×ˢ (univ : Finset A),
      H.law.q z.1 * r.right.prob z * φ (r.next z)) = _
    rw [sum_product]
    simp only [mul_assoc,← mul_sum]
    exact (r.realizes.right (fun y => ∑ b, conditional D.atoms D.q f a y b * φ (y,b))).trans
      (condition_mean r.positive.2 f a φ)

variable (g : Y → Z)

def observation : Transition (extend H.law r.left r.right) where
  joint := (r.advances.map (fun z => (g z.1,z.2))).marginal
  prior := (r.advances.map (fun z => g z.1)).marginal

abbrev history := append H r.left r.right (r.observation g)

theorem shield {ε : ℝ} (h : H.Shield ε) (hp : cost D.atoms D.p f a g ≤ ε)
    (hq : cost D.atoms D.q f a g ≤ ε) : (r.history g).Shield ε := by
  refine append_shield H r.left r.right (r.observation g) h ?_ ?_ ?_ ?_
  · intro x hx
    exact conditional_total r.positive.1 ((r.realizes.map g).maps x hx) a
  · intro x hx
    exact conditional_total r.positive.2 ((r.realizes.map g).maps x hx) a
  · exact (r.realizes.left (fun y => ∑ b, |conditional D.atoms D.p f a y b -
      conditional D.atoms D.p (g ∘ f) a (g y) b|)).trans_le hp
  exact (r.realizes.right (fun y => ∑ b, |conditional D.atoms D.q f a y b -
      conditional D.atoms D.q (g ∘ f) a (g y) b|)).trans_le hq

end Reveal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace
end
