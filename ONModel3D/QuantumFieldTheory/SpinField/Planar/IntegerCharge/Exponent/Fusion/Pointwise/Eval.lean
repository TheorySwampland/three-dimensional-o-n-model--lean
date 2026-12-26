module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Pointwise.Setup

/-! The signed product respects addition of marks and conjugation
under reflection. Only values at the marked points enter the product. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Pointwise

open Basic QFTInfra.Foundation
open scoped ComplexConjugate

theorem eval_add (u v : Marks) (f : Point 2 → ℂ) :
    eval (u+v) f = eval u f * eval v f := by
  simp only [eval,Prod.fst_add,Prod.snd_add,Multiset.map_add,Multiset.prod_add,map_mul]
  exact mul_mul_mul_comm ..

theorem eval_tags {n : ℕ} (p : Fin n → Sign) (x : Config 2 n) (f : Point 2 → ℂ) :
    eval (tags p x) f = ∏ i, (p i).eval (f (x i)) := by
  induction n with
  | zero => simp [tags,eval]
  | succ n ih =>
    rw [tags,Fin.sum_univ_succ,Fin.prod_univ_succ,eval_add,
      ← ih (fun i => p i.succ) (fun i => x i.succ)]
    cases p 0 <;> simp [tags,mark,eval,Sign.eval]

theorem eval_reflected (u : Marks) (f : Point 2 → ℂ) :
    eval (reflected u) f = conj (eval u (f ∘ theta)) := by
  simp only [eval,reflected,move,theta,Prod.fst_swap,Prod.snd_swap,Multiset.map_map,
    map_mul,starRingEnd_self_apply]
  exact mul_comm ..

theorem eval_congr (u : Marks) {f g : Point 2 → ℂ}
    (he : ∀ x ∈ support u, f x = g x) : eval u f = eval u g := by
  have hp : u.1.map f = u.1.map g :=
    Multiset.map_congr rfl fun x hx => he x (Multiset.mem_add.mpr (.inl hx))
  have hn : u.2.map f = u.2.map g :=
    Multiset.map_congr rfl fun x hx => he x (Multiset.mem_add.mpr (.inr hx))
  rw [eval,eval,hp,hn]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Pointwise
