module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Layer
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Data.Finsupp.Multiset

/-! A multiset table induces a linear evaluation of graph polynomials. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Word


open Finset MvPolynomial
open scoped Classical

variable {I σ E : Type} [AddCommMonoid E] [Module ℂ E]

def evaluate (f : Multiset σ → E) : MvPolynomial σ ℂ →ₗ[ℂ] E :=
  (basisMonomials σ ℂ).constr ℂ (fun d => f d.toMultiset)

theorem evaluate_prod (f : Multiset σ → E) (s : Finset I) (x : I → σ) :
    evaluate f (∏ i ∈ s, X (x i)) = f (s.val.map x) := by
  let d := fun i => Finsupp.single (x i) (1 : ℕ)
  have hd : (∑ i ∈ s, d i).toMultiset = s.val.map x := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [sum_insert hi,Finsupp.toMultiset_add,ih,insert_val_of_notMem hi,
        Multiset.map_cons]
      simp only [d,Finsupp.toMultiset_single,one_smul,Multiset.singleton_add]
  change evaluate f (∏ i ∈ s, monomial (d i) 1) = _
  rw [← monomial_sum_one,← hd]
  exact (basisMonomials σ ℂ).constr_basis ℂ (fun e => f e.toMultiset) _

def read (f : Multiset σ → ℂ) : MvPolynomial σ ℂ →ₗ[ℂ] ℂ := evaluate f

theorem read_prod (f : Multiset σ → ℂ) (s : Finset I) (x : I → σ) :
    read f (∏ i ∈ s, X (x i)) = f (s.val.map x) :=
  evaluate_prod f s x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Word
end
