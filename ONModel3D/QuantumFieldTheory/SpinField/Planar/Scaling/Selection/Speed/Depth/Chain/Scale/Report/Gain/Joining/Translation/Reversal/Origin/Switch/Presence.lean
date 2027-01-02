module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Available
import Mathlib.Tactic.Ring

/-! The mixed difference of the restrictions to subdomains selects precisely those terms which use every switched site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Switch

open Finset
open scoped Classical

variable {E X W : Finset Site}

def difference (f : Finset Site → ℝ) (E X : Finset Site) :=
  ∑ Y ∈ X.powerset, (-1:ℝ)^(X \ Y).card * f (E ∪ Y)

theorem selector (hd : Disjoint E X) (hw : W ⊆ E ∪ X) (a : ℝ) :
    difference (fun U => if W ⊆ U then a else 0) E X =
      if X ⊆ W then a else 0 := by
  let b := fun i => if i ∈ W then (0:ℝ) else -1
  have h : (∏ i ∈ X, (1+b i)) * a = if X ⊆ W then a else 0 := by
    by_cases hx : X ⊆ W
    · rw [ite_eq_left hx,prod_eq_one,one_mul]
      exact fun i hi => by rw [show b i = 0 from ite_eq_left (hx hi),add_zero]
    obtain ⟨i,hi,hw'⟩ := not_subset.mp hx
    rw [ite_eq_right hx,prod_eq_zero hi,zero_mul]
    rw [show b i = -1 from ite_eq_right hw',add_neg_cancel]
  rw [← h,prod_add (fun _ => (1:ℝ)) b X,sum_mul,difference]
  refine sum_congr rfl fun Y _ => ?_
  rw [prod_const_one,one_mul]
  by_cases hy : W ⊆ E ∪ Y
  · rw [ite_eq_left hy,← prod_const (s := X \ Y)]
    refine congrArg (· * a) (prod_congr rfl fun i hi => ?_)
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hi
    have h₀ : i ∉ W := fun hi => (mem_union.mp (hy hi)).elim
      (fun he => disjoint_left.mp hd he hx) hn
    exact (show b i = -1 from ite_eq_right h₀).symm
  obtain ⟨i,hi,hn⟩ := not_subset.mp hy
  have hi' : i ∈ X \ Y := mem_sdiff.mpr
    ⟨(mem_union.mp (hw hi)).resolve_left (fun he => hn (mem_union_left _ he)),
      fun he => hn (mem_union_right _ he)⟩
  rw [ite_eq_right hy,mul_zero,prod_eq_zero hi' (show b i = 0 from ite_eq_left hi),zero_mul]

theorem difference_sum {I : Type} [Fintype I] (hd : Disjoint E X)
    (sites : I → Finset Site) (charge : I → ℝ) (hw : ∀ i, sites i ⊆ E ∪ X) :
    difference (fun U => ∑ i, if sites i ⊆ U then charge i else 0) E X =
      ∑ i, if X ⊆ sites i then charge i else 0 := by
  simp only [difference,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => selector hd (hw i) (charge i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Switch
end
