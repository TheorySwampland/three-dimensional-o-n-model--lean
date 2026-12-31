module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Fibre.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Remove the bounded cuts on both sides of a local comparison.
Only the reference law on each side prices its own approximation. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Fibre

open Finset UniqueCFT.Report
open Chain.Scale.Report.Gain.Carrier.Balance
open Meet.Reading.Orbit.Insertion (Degree)
open Recovery.Letter (Word)
open scoped Classical

structure Cut {X : Type} [Fintype X] (P : Precision) (p : Law X) (k : ℕ)
    (a b : X → ℝ) : Prop where
  uniform : ∀ x, |b x| ≤ P.H^5
  error : Moment p k (P.err 5) (fun x => a x - b x)

variable {X I Z : Type} [Fintype X] {P : Precision} {d k N s : ℕ}

theorem Cut.price {p : Law X} {a b : X → ℝ} (h : Cut P p k a b) (hk : 0 < k) :
    Moment p k (P.H^6) a := by
  have he := h.error.mono (P.err_le 5)
  have hb := Moment.uniform p k (P.pow_pos _).le h.uniform
  refine ((he.add hb hk).mono ?_).dom ?_
  · rw [← two_mul,← mul_assoc]
    exact P.increase (by norm_num) _
  intro x
  simp only [sub_add_cancel,le_refl]

theorem Budget.cut (h : Budget P d) (hk : 0 < k) {p : Law X}
    (v : X → I) {A B f g : X → ℝ}
    (hE : Cut P p (order d k) A B) (hf : Cut P p (order d k) f g) :
    Moment p k (P.err (exponent d))
      (fun x => response p v d A f x - response p v d B g x) :=
  h.replace hk v (hE.price (order_pos _ hk))
    (fun y => (hE.uniform y).trans (P.pow_mono (by decide)))
    (fun y => (hf.uniform y).trans (P.pow_mono (by decide)))
    (hE.error.relax (by decide)) (hf.error.relax (by decide))

theorem Budget.compare (h : Budget P d) (hk : 0 < k)
    {p : Law (Word X N)} {q : Law (Word X s)} {b : X → Z} {u : Word X N → Word X s}
    (hu : Image p q u) (ht : Sees (terminal b) (terminal b ∘ u))
    {E : Finset (Fin (d+1)) → Word X N → ℝ} {F : Finset (Fin (d+1)) → Word X s → ℝ}
    {A f : Word X N → ℝ} {B g t : Word X s → ℝ}
    (hE : Degree 1 E) (hF : Degree 1 F)
    (hA : Cut P p (order d k) A (E ∅)) (hB : Cut P q (order d k) B (F ∅))
    (hf : Cut P p (order d k) f (t ∘ u)) (hg : Cut P q (order d k) g t)
    (hs : ∀ R : Finset (Fin (d+1)), R.Nonempty → Split P b u p q d k t (E R) (F R)) :
    Moment p k (P.err (exponent d+5))
      (fun x => response p (terminal b) d A f x - response q (terminal b) d B g (u x)) := by
  have h₀ := h.ring hk hu ht (fun y => (hg.uniform y).trans (P.pow_mono (by decide))) hE hF hs
  have h₁ := h.cut hk (terminal b) hA hf
  have h₂ := (hu.moment _).mpr (h.cut hk (terminal b) hB hg).reverse
  exact ((h₁.chain h₀ hk).chain h₂ hk).relax (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Fibre
