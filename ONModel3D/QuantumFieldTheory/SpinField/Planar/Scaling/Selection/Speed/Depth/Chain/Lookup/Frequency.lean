module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Channel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Finite real trigonometric tables are closed under sums and products.
A sine at a single input coordinate uses only two frequencies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup

open Selection.Letter.Period.Magnetic (Trig Trigonometric)
open UniqueCFT.Report (Law)
open scoped Classical

variable {I J A : Type} [Fintype I] [Fintype J] [Fintype A]

variable {f g : (I → ℝ) → ℝ}

theorem constant (c : ℝ) : Trig (fun _ : I → ℝ => c) := by
  refine ⟨Unit, inferInstance, fun _ => c, fun _ _ => 0, fun x => ?_⟩
  simp

theorem plus (hf : Trig f) (hg : Trig g) : Trig (fun x => f x + g x) := by
  obtain ⟨U,_,a,u,hu⟩ := hf
  obtain ⟨V,_,b,v,hv⟩ := hg
  refine ⟨U ⊕ V, inferInstance, Sum.elim a b, Sum.elim u v, fun x => ?_⟩
  rw [Complex.ofReal_add, hu, hv, Fintype.sum_sum_type]
  rfl

theorem times (hf : Trig f) (hg : Trig g) : Trig (fun x => f x * g x) := by
  obtain ⟨U,_,a,u,hu⟩ := hf
  obtain ⟨V,_,b,v,hv⟩ := hg
  refine ⟨U × V, inferInstance, fun p => a p.1 * b p.2, fun p => u p.1 + v p.2, fun x => ?_⟩
  rw [Complex.ofReal_mul, hu, hv, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, Complex.ofReal_add,
    mul_add, Complex.exp_add]
  ring

theorem total (h : J → (I → ℝ) → ℝ) (hh : ∀ j, Trig (h j)) :
    Trig (fun x => ∑ j, h j x) := by
  suffices ∀ s : Finset J, Trig (fun x => ∑ j ∈ s, h j x) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (constant (I := I) 0)
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact plus (hh j) ih

theorem product (h : J → (I → ℝ) → ℝ) (hh : ∀ j, Trig (h j)) :
    Trig (fun x => ∏ j, h j x) := by
  suffices ∀ s : Finset J, Trig (fun x => ∏ j ∈ s, h j x) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using (constant (I := I) 1)
  | @insert j s hj ih =>
    simp only [Finset.prod_insert hj]
    exact times (hh j) ih

theorem sine (t : ℝ) (i : I) : Trig (fun x : I → ℝ => Real.sin (t*x i)) := by
  let w : I → ℝ := fun j => if j = i then t else 0
  refine ⟨Bool, inferInstance, fun b => if b then (2*Complex.I)⁻¹ else -(2*Complex.I)⁻¹,
    fun b => if b then w else -w, fun x => ?_⟩
  have he : ∑ j, w j * x j = t * x i := by simp [w, ite_mul]
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, Pi.neg_apply,
    neg_mul, Finset.sum_neg_distrib, he, Complex.ofReal_sin, Complex.ofReal_neg]
  rw [mul_comm Complex.I, mul_comm Complex.I, Complex.exp_mul_I, Complex.exp_mul_I,
    Complex.sin_neg, Complex.cos_neg]
  field_simp
  ring
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup
end
