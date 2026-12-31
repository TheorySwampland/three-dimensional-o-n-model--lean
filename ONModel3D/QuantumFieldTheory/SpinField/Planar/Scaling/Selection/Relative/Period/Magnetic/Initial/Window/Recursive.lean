module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Window.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Joint
import Mathlib.Tactic.Ring

/-! Lift a reading on ordinary diagram tuples one coordinate at
a time. The last block is a fixed smeared exterior word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Window

open MeasureTheory Network Network.Flow Critical Finset
open Slot (Mass Local point)
open Mobius.Table (monic)
open Stress.Multiple.Expansion.Window (Block)
open QFTInfra.Foundation (Point)
open scoped Classical

variable {κ : Type} {F : Network.Flow.Frame κ} {u q d : ℝ}
    {η : Wide} {g : Layout F u q} {n : ℕ}

theorem fixed_tail {f : (Fin (n+1) → Mass F u) → ℝ} (hf : Separate f)
    (x : Fin n → Mass F u) : Tested (fun M => f (Fin.cons M x)) := by
  have he (M) : Function.update (Fin.cons 0 x : Fin (n+1) → Mass F u) 0 M = Fin.cons M x := by
    funext i
    cases i using Fin.cases with
    | zero => simp
    | succ i => simp
  simpa only [he] using hf (Fin.cons 0 x) 0

theorem fixed_head {f : (Fin (n+1) → Mass F u) → ℝ} (hf : Separate f)
    (M : Mass F u) : Separate (fun x => f (Fin.cons M x)) := by
  intro x i
  have he (m) : Function.update (Fin.cons M x : Fin (n+1) → Mass F u) i.succ m =
      Fin.cons M (Function.update x i m) := by
    funext j
    cases j using Fin.cases with
    | zero => simp [Function.update_of_ne i.succ_ne_zero.symm]
    | succ j =>
      by_cases hj : j = i
      · subst j; simp
      simp [Function.update_of_ne hj,Function.update_of_ne ((Fin.succ_injective _).ne hj)]
  simpa only [he] using hf (Fin.cons M x) i.succ

def emit (g : Layout F u q) (d : ℝ) (r : Spacing) (z : Point 2) (y : Sample) : Mobius.Table :=
  ((∏ i, (g.unitAt y.2 i).val^d) * (r.val^d)^y.1.1) • monic y.1.2 (image r z y.2)

def OnPoints (g : Layout F u q) (η : Wide) (d : ℝ)
    (r : Fin n → Spacing) (z : Fin n → Point 2) (b : Block)
    (H : Mobius.Table → ℝ) (f : (Fin n → Mass F u) → ℝ) : Prop :=
  ∀ x : Fin n → Sample, (∀ i, Good q (x i).2) →
    f (fun i => point η (g.graph (x i))) =
      integrate b (fun t => H ((∏ i, emit g d (r i) (z i) (x i)) * t))

variable {r : Fin n → Spacing} {z : Fin n → Point 2} {b : Block}
    {H : Mobius.Table → ℝ} {f : (Fin n → Mass F u) → ℝ}

theorem recursive (hw : Admissible F η d) (hf : Separate f)
    (h : OnPoints g η d r z b H f) (hh : ∀ (a : ℝ) x, H (a • x) = H x * a)
    (p : Fin n → Polynomial q) :
    f (fun i => (p i).mass g hw) =
      fold b (fun i => (block (p i)).place d (r i) (z i)) H := by
  induction n generalizing H with
  | zero =>
    have he := h Fin.elim0 (fun i => Fin.elim0 i)
    rw [fold]
    simp only [prod_of_isEmpty,one_mul] at he
    exact (congrArg f (Subsingleton.elim _ _)).trans he
  | succ n ih =>
    let y := fun i : Fin n => (p i.succ).mass g hw
    have hy : (fun i => (p i).mass g hw) = Fin.cons ((p 0).mass g hw) y := by
      funext i
      cases i using Fin.cases <;> simp [y]
    rw [hy,fold,integrate_place]
    refine evaluate (p 0) hw (fixed_tail hf y) _ ?_
    intro x hx
    let s := draw (p 0).color x
    let M := point η (g.graph s)
    let P := emit g d (r 0) (z 0) s
    have hp : OnPoints g η d (Fin.tail r) (Fin.tail z) b (fun t => H (P*t))
        (fun w => f (Fin.cons M w)) := by
      intro w hw
      have h' (i : Fin (n+1)) : Good q ((Fin.cons s w : Fin (n+1) → Sample) i).2 := by
        cases i using Fin.cases with
        | zero => exact hx
        | succ i => exact hw i
      have he := h (Fin.cons s w) h'
      rw [Fin.prod_univ_succ] at he
      have hcons : (fun i => point η (g.graph ((Fin.cons s w : Fin (n+1) → Sample) i))) =
          Fin.cons M (fun i => point η (g.graph (w i))) := by
        funext i
        cases i using Fin.cases <;> simp [M]
      rw [hcons] at he
      simp only [Fin.cons_zero,Fin.cons_succ,mul_assoc] at he
      exact he
    have h' := ih (fixed_head hf M) hp (fun a t => by
      rw [mul_smul_comm,hh]) (Fin.tail p)
    let Q := monic (p 0).color (image (r 0) (z 0) x)
    let c := (∏ i, (g.unitAt x i).val^d) * ((r 0).val^d)^(p 0).n
    have he : (fun t => H (P*t)) = (fun t => H (Q*t)*c) := by
      funext t
      change H ((c • Q)*t) = _
      rw [smul_mul_assoc,hh]
    rw [he,fold_mul] at h'
    refine h'.trans ?_
    exact (mul_comm _ c).trans (mul_assoc _ _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Window
end
