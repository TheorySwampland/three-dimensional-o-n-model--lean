module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Eliminate

/-! Evaluate all private fibers against a fixed observed vector. The
coordinates may be dependent. The conditional row can be evaluated
on that vector before summing over the corresponding private atom. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Physical.TreeLaw

open UniqueCFT.Report (Law)

variable {I B : Type} [Fintype I] [DecidableEq I] [Fintype B]
    {A : I → Type} [∀ i, Fintype (A i)]

def visible (π : ∀ i, A i → B) (x : ∀ i, A i) : I → B :=
  fun i => π i (x i)

theorem split (π : ∀ i, A i → B) (f : (I → B) → ℝ)
    (P : (I → B) → ∀ i, Law (A i))
    (Q : (I → B) → I → Law B)
    (hp : ∀ y i g, (P y i).mean (g ∘ π i) = (Q y i).mean g) :
    (∑ x, (∏ i, (P (visible π x) i).mass (x i)) * f (visible π x)) =
      ∑ y, (∏ i, (Q y i).mass (y i)) * f y := by
  let S := fun (y : I → B) i a => if π i a = y i then (P y i).mass a else 0
  have he (y i) : (Q y i).mass (y i) = ∑ a, S y i a := by
    have h := hp y i (fun a => if a = y i then 1 else 0)
    simpa [Law.mean,S] using h.symm
  simp_rw [he,Fintype.prod_sum (S _),sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single_of_mem (visible π x) (mem_univ _)]
  · simp [S,visible]
  intro y _ h
  have hz : ∃ i, π i (x i) ≠ y i := by
    by_contra! hn
    exact h (funext fun i => (hn i).symm)
  obtain ⟨i,hi⟩ := hz
  exact mul_eq_zero_of_left (prod_eq_zero (mem_univ i) (ite_eq_right hi)) _

end Physical.TreeLaw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
