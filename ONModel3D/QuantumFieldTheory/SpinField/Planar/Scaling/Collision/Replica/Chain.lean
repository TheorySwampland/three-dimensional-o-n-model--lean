module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Graph
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Chain.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Chain.Vertical

/-! The vertical chain bound in endpoint/positive.md (2). The first
vertical jump contributes its oriented rate v. Before that jump the
horizontal propagator is exactly the single-copy two-point function. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica

open NonGaussian.Bridge

variable {I E : Type} [Fintype I] [Fintype E]
    (g : Graph I E) (v : I → ℝ) (hv : 0 ≤ v)
include hv

/-- No size condition on the vertical rates is needed to cut the chain. -/
theorem chain (i j : Bool × I) :
    response (double g v hv) 1 i j ≤
      (if i.1 = j.1 then response g 1 i.2 j.2 else 0) +
        ∑ x, response g 1 i.2 x * v x * response (double g v hv) 1 (!i.1,x) j := by
  classical
  have h := Chain.vertical g v hv i j
  simp_rw [response_zero] at h
  rw [Fintype.sum_prod_type,Fintype.sum_bool] at h
  rcases i with ⟨_ | _,i⟩ <;> simpa using h

/-- Summing over the copy of the starting point removes the layer flip.
Only one copy contributes the term with no vertical jump. -/
theorem chain_sum (i : I) (j : Bool × I) :
    (∑ b : Bool, response (double g v hv) 1 (b,i) j) ≤ response g 1 i j.2 +
      ∑ x, response g 1 i x * v x * ∑ b : Bool, response (double g v hv) 1 (b,x) j := by
  rw [Fintype.sum_bool]
  refine (add_le_add (chain g v hv (true,i) j) (chain g v hv (false,i) j)).trans_eq ?_
  rw [add_add_add_comm,← Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun x _ => ?_)
  · cases j.1 <;> simp
  · rw [Fintype.sum_bool,mul_add,add_comm]
    rfl

/-- Compare one column with any supersolution. The weight need only be
positive and contractive at points that carry vertical coupling. -/
theorem chain_le (j : Bool × I) {p : I → ℝ} {U : Bool × I → ℝ}
    (hp : ∀ i, v i ≠ 0 → 0 < p i)
    (hr : ∀ i, v i ≠ 0 → (∑ x, response g 1 i x * v x * p x) < p i)
    (hU : ∀ i : Bool × I, (if i.1 = j.1 then response g 1 i.2 j.2 else 0) +
      (∑ x, response g 1 i.2 x * v x * U (!i.1,x)) ≤ U i) (i : Bool × I) :
    response (double g v hv) 1 i j ≤ U i := by
  classical
  let S := Finset.univ.filter fun a : Bool × I => v a.2 ≠ 0
  refine Chain.le_supersolution_on (next := fun a x => (!a.1,x))
    (K := fun a x => response g 1 a.2 x * v x) (p := fun a => p a.2)
    (D := fun a => response (double g v hv) 1 a j)
    (A := fun a => if a.1 = j.1 then response g 1 a.2 j.2 else 0) S
    (fun a x => mul_nonneg (response_nonneg g _ _ _) (hv x)) ?_
    (fun a ha => hp _ (Finset.mem_filter.mp ha).2)
    (fun a ha => hr _ (Finset.mem_filter.mp ha).2)
    (fun a => chain g v hv a j) hU i
  intro a x hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,right_ne_zero_of_mul hx⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica
