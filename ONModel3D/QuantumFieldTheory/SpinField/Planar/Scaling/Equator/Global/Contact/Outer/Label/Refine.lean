module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Label.Ring
import Mathlib.Tactic.Linarith

/-! A refined ring label can still use the coarse conditional average
in each refined cell. Its own conditional average incurs at most twice
the coarse mean absolute error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Label

open Redraw Finset

private theorem refine_column {X K I : Type} [Fintype X] [Fintype K] [Fintype I]
    [DecidableEq K] [DecidableEq I] (a : X → K) (c : X → I) {w g : X → ℝ}
    (hw : ∀ x, 0 ≤ w x) (hz : ∀ x, w x = 0 → g x = 0) :
    let f := fun x => (a x,c x)
    (∑ x, |g x - (w x / mass f w (f x)) * mass f g (f x)|) ≤
      2 * ∑ x, |g x - (w x / mass a w (a x)) * mass a g (a x)| := by
  let r (x : X) := g x / w x
  have hr (x : X) : g x = w x * r x := by
    by_cases h : w x = 0
    · simp only [h,hz x h,zero_mul]
    exact (mul_div_cancel₀ _ h).symm
  have he {C : Type} [DecidableEq C] (f : X → C) (x : X) :
      |g x - (w x / mass f w (f x)) * mass f g (f x)| =
        w x * |r x - mean f w r (f x)| := by
    have hmass : mass f g (f x) = weighted f w r (f x) := by
      unfold mass weighted
      exact sum_congr rfl fun y _ => by simpa only [smul_eq_mul] using hr y
    rw [hmass,hr x,div_eq_mul_inv,mul_assoc,← mul_sub,abs_mul,abs_of_nonneg (hw x)]
    rfl
  dsimp only
  simp only [he (fun x => (a x,c x)),he a]
  exact mean_error (f := fun x => (a x,c x)) hw r (fun k => mean a w r k.1)

variable {U V K L I J : Type} [Fintype U] [Fintype V]

/-- Keep the right ring fixed while refining the left label. -/
theorem left_refine [Fintype K] [Fintype I] [DecidableEq K] [DecidableEq I]
    (p : U × V → ℝ) (hp : ∀ x, 0 ≤ p x) (a : U → K) (c : U → I) :
    let u := fun s => ∑ t, p (s,t)
    (∑ x, |p x - redrawLeft (fun s => (a s,c s)) u p x|) ≤
      2 * ∑ x, |p x - redrawLeft a u p x| := by
  let u (s : U) := ∑ t, p (s,t)
  have hu (s : U) : 0 ≤ u s := sum_nonneg fun _ _ => hp _
  have hz (s : U) (t : V) (h : u s = 0) : p (s,t) = 0 := by
    exact ((single_le_sum (fun y _ => hp (s,y)) (mem_univ t)).trans_eq h).antisymm (hp _)
  have hsum (F : U × V → ℝ) : (∑ x, F x) = ∑ t, ∑ s, F (s,t) := by
    rw [Fintype.sum_prod_type,sum_comm]
  change (∑ x, |p x - redrawLeft (fun s => (a s,c s)) u p x|) ≤
    2 * ∑ x, |p x - redrawLeft a u p x|
  rw [hsum,hsum,mul_sum]
  exact sum_le_sum fun t _ => refine_column a c hu (fun s => hz s t)

/-- Keep the left ring fixed while refining the right label. -/
theorem right_refine [Fintype L] [Fintype J] [DecidableEq L] [DecidableEq J]
    (p : U × V → ℝ) (hp : ∀ x, 0 ≤ p x) (b : V → L) (e : V → J) :
    let v := fun t => ∑ s, p (s,t)
    (∑ x, |p x - redrawRight (fun t => (b t,e t)) v p x|) ≤
      2 * ∑ x, |p x - redrawRight b v p x| := by
  let v (t : V) := ∑ s, p (s,t)
  have hv (t : V) : 0 ≤ v t := sum_nonneg fun _ _ => hp _
  have hz (s : U) (t : V) (h : v t = 0) : p (s,t) = 0 := by
    exact ((single_le_sum (fun x _ => hp (x,t)) (mem_univ s)).trans_eq h).antisymm (hp _)
  change (∑ x, |p x - redrawRight (fun t => (b t,e t)) v p x|) ≤
    2 * ∑ x, |p x - redrawRight b v p x|
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,mul_sum]
  exact sum_le_sum fun s _ => refine_column b e hv (fun t => hz s t)

theorem ringError_refine_left [Fintype K] [Fintype I] [DecidableEq K] [DecidableEq I] [DecidableEq L]
    (p : U × V → ℝ) (hp : ∀ x, 0 ≤ p x) (a : U → K) (b : V → L) (c : U → I) :
    ringError (fun u => (a u,c u)) b p ≤ 2 * ringError a b p := by
  unfold ringError
  have h := left_refine p hp a c
  have hh : 0 ≤ ∑ x, |p x - redrawRight b (fun v => ∑ u, p (u,v)) p x| :=
    sum_nonneg fun _ _ => abs_nonneg _
  linarith only [h,hh]

theorem ringError_refine_right [Fintype L] [Fintype J] [DecidableEq K] [DecidableEq L] [DecidableEq J]
    (p : U × V → ℝ) (hp : ∀ x, 0 ≤ p x) (a : U → K) (b : V → L) (e : V → J) :
    ringError a (fun v => (b v,e v)) p ≤ 2 * ringError a b p := by
  unfold ringError
  have h := right_refine p hp b e
  have hh : 0 ≤ ∑ x, |p x - redrawLeft a (fun u => ∑ v, p (u,v)) p x| :=
    sum_nonneg fun _ _ => abs_nonneg _
  linarith only [h,hh]

/-- Both labels can be refined together with the same factor of two. -/
theorem ringError_refine [Fintype K] [Fintype L] [Fintype I] [Fintype J]
    [DecidableEq K] [DecidableEq L] [DecidableEq I] [DecidableEq J]
    (p : U × V → ℝ) (hp : ∀ x, 0 ≤ p x) (a : U → K) (b : V → L) (c : U → I) (e : V → J) :
    ringError (fun u => (a u,c u)) (fun v => (b v,e v)) p ≤ 2 * ringError a b p := by
  unfold ringError
  rw [mul_add]
  exact add_le_add (left_refine p hp a c) (right_refine p hp b e)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Label
end
