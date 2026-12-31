module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Survey
public import UniqueCFT.Lattice.Report.Law
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Ring

/-! A finite private history. Each cell is sampled only after all
coordinates used by its row. When removing a final coordinate from a
partial history its probability becomes one point mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier

open Finset MeasureTheory
open scoped Classical

open UniqueCFT.Report (Law)

/-- The spin configuration is fixed while the finite history is generated. -/
structure Ordered (I : Type) (A : I → Type) [∀ i, Fintype (A i)] (Ω : Type) where
  level : I → ℕ
  kernel : ∀ i, Ω → (∀ j, A j) → Law (A i)
  earlier : ∀ i σ x y, (∀ j, level j < level i → x j = y j) →
    kernel i σ x = kernel i σ y

namespace Ordered

variable {I Ω : Type} {A : I → Type} [∀ i, Fintype (A i)]

variable (K : Ordered I A Ω) (σ : Ω)

def refresh (i : I) (f : (∀ i, A i) → ℝ) (w : (∀ i, A i)) :=
  (K.kernel i σ w).mean fun y => f (Function.update w i y)

private def swap (i : I) : ((∀ i, A i) × A i) ≃ ((∀ i, A i) × A i) where
  toFun p := (Function.update p.1 i p.2,p.1 i)
  invFun p := (Function.update p.1 i p.2,p.1 i)
  left_inv := by intro p; simp
  right_inv := by intro p; simp

def slot (w₀ : (∀ i, A i)) (S : Finset I) (w : (∀ i, A i)) (i : I) : ℝ :=
  if i ∈ S then (K.kernel i σ w).mass (w i) else if w i = w₀ i then 1 else 0

variable [Fintype I] (w₀ : (∀ i, A i))

def mass (w : (∀ i, A i)) := ∏ i, (K.kernel i σ w).mass (w i)

def eval (S : Finset I) (f : (∀ i, A i) → ℝ) :=
  ∑ w, (∏ i, K.slot σ w₀ S w i) * f w

theorem eval_empty (f : (∀ i, A i) → ℝ) : K.eval σ w₀ ∅ f = f w₀ := by
  simp only [eval,slot,notMem_empty,ite_false,Fintype.prod_boole,
    ← funext_iff,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]

theorem eval_all (f : (∀ i, A i) → ℝ) :
    K.eval σ w₀ univ f = ∑ w, K.mass σ w * f w := by
  simp only [eval,slot,mass,mem_univ,ite_true]

private theorem peel {S : Finset I} {i : I} (hi : i ∈ S)
    (ht : ∀ j ∈ S, K.level j ≤ K.level i) (w : (∀ i, A i)) (y : A i) :
    (∏ j, K.slot σ w₀ (S.erase i) (Function.update w i y) j) *
      (K.kernel i σ (Function.update w i y)).mass (w i) =
      (∏ j, K.slot σ w₀ S w j) * (if y = w₀ i then 1 else 0) := by
  have hk (j : I) (hj : j ∈ S) : K.kernel j σ (Function.update w i y) = K.kernel j σ w :=
    K.earlier j σ _ _ fun k h => Function.update_of_ne
      (fun he => ne_of_lt (lt_of_lt_of_le h (ht j hj)) (congrArg K.level he)) ..
  have hr : ∏ j ∈ univ.erase i, K.slot σ w₀ (S.erase i) (Function.update w i y) j =
      ∏ j ∈ univ.erase i, K.slot σ w₀ S w j := by
    refine prod_congr rfl fun j hj => ?_
    have hn := (mem_erase.mp hj).1
    by_cases hs : j ∈ S
    · rw [slot,slot,ite_eq_left (mem_erase.mpr ⟨hn,hs⟩),ite_eq_left hs,hk j hs,Function.update_of_ne hn]
    simp only [slot,mem_erase,hs,and_false,ite_false,Function.update_of_ne hn]
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ (fun j => K.slot σ w₀ S w j)
      (mem_univ i),hr,hk i hi]
  simp only [slot,notMem_erase,ite_false,Function.update_self,hi,ite_true]
  ring

theorem remove {S : Finset I} {i : I} (hi : i ∈ S)
    (ht : ∀ j ∈ S, K.level j ≤ K.level i) (f : (∀ i, A i) → ℝ) :
    K.eval σ w₀ S f = K.eval σ w₀ (S.erase i) (K.refresh σ i f) := by
  let g (p : (∀ i, A i) × A i) := (∏ j, K.slot σ w₀ (S.erase i) p.1 j) *
    (K.kernel i σ p.1).mass p.2 * f (Function.update p.1 i p.2)
  have he (p : (∀ i, A i) × A i) : g (swap i p) =
      (∏ j, K.slot σ w₀ S p.1 j) * (if p.2 = w₀ i then 1 else 0) * f p.1 := by
    simp only [g,swap,Equiv.coe_fn_mk,Function.update_idem,Function.update_eq_self,
      K.peel σ w₀ hi ht]
  have hh := (swap i).sum_comp g
  simp only [he,Fintype.sum_prod_type,mul_ite,mul_one,mul_zero,ite_mul,zero_mul,
    sum_ite_eq',mem_univ,ite_true] at hh
  refine hh.trans ?_
  simp only [eval,g,refresh,Law.mean,mul_sum,mul_assoc]

end Ordered

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier
end
