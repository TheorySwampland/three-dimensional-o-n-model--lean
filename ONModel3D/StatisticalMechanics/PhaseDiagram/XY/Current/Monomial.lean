module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Product
import Mathlib.MeasureTheory.Group.Integral

/-! An array of nonnegative arrow multiplicities carries a single
circle-valued charge. Haar integration selects exactly the trivial charge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace XY

open scoped ComplexConjugate

namespace Current

variable {I D : Type}

def evalHom (x : I → Circle) : Charge I →* Circle where
  toFun p := p x
  map_one' := rfl
  map_mul' _ _ := rfl

def complexTest (p : Charge I) : C(I → Circle,ℂ) :=
  ⟨fun x => (p x : ℂ),(show Continuous fun y : Circle => (y:ℂ) from continuous_subtypeVal).comp
    (map_continuous p)⟩

@[simp] theorem complexTest_apply (p : Charge I) (x : I → Circle) :
    complexTest p x = (p x : ℂ) := rfl

theorem complexTest_mul (p q : Charge I) (x : I → Circle) :
    complexTest (p*q) x = complexTest p x * complexTest q x :=
  Circle.coe_mul _ _

variable [Fintype D]

def monomial (q : D → Charge I) (m : D → ℕ) : Charge I := ∏ i, q i ^ m i

theorem monomial_apply (q : D → Charge I) (m : D → ℕ) (x : I → Circle) :
    monomial q m x = ∏ i, (q i x) ^ m i := by
  change evalHom x (∏ i, q i ^ m i) = _
  rw [map_prod]
  simp only [map_pow]
  rfl

theorem monomial_mul (q : D → Charge I) (m n : D → ℕ) :
    monomial q (m+n) = monomial q m * monomial q n := by
  simp only [monomial,Pi.add_apply,pow_add,Finset.prod_mul_distrib]

theorem monomial_zero (q : D → Charge I) : monomial q 0 = 1 := by simp [monomial]

theorem monomial_single [DecidableEq D] (q : D → Charge I) (i : D) (n : ℕ) :
    monomial q (Pi.single i n) = (q i)^n := by
  rw [monomial,Finset.prod_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [Pi.single_eq_same]
  · intro j _ h
    rw [Pi.single_eq_of_ne h,pow_zero]

theorem complexTest_monomial (q : D → Charge I) (m : D → ℕ) :
    complexTest (monomial q m) = ∏ i, complexTest (q i) ^ m i := by
  ext x
  simp only [complexTest_apply,monomial_apply,ContinuousMap.prod_apply,ContinuousMap.pow_apply]
  exact (map_prod Circle.coeHom (fun i => q i x ^ m i) Finset.univ).trans
    (Finset.prod_congr rfl fun _ _ => Circle.coe_pow _ _)

def weight (A : D → ℝ) (m : D → ℕ) : ℝ :=
  ∏ i, A i ^ m i / (m i).factorial

theorem weight_zero (A : D → ℝ) : weight A 0 = 1 := by simp [weight]

theorem weight_nonneg {A : D → ℝ} (h : ∀ i, 0 ≤ A i) (m : D → ℕ) : 0 ≤ weight A m :=
  Finset.prod_nonneg fun i _ => div_nonneg (pow_nonneg (h i) _) (by positivity)

variable [Fintype I]

theorem orthogonality (p : Charge I) [Decidable (p = 1)] :
    (∫ x, complexTest p x ∂product I) = if p = 1 then 1 else 0 := by
  split
  · rename_i h
    subst p
    simp [complexTest_apply]
  · rename_i h
    have hn : ∃ x, p x ≠ 1 := by
      by_contra! hc
      exact h (DFunLike.ext _ _ fun x => hc x)
    obtain ⟨x,hx⟩ := hn
    have he := integral_mul_left_eq_self (complexTest p) x (μ := product I)
    simp only [complexTest_apply,map_mul,Circle.coe_mul,integral_const_mul] at he
    have hx' : (p x : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr fun hp => hx (Circle.ext hp)
    exact (mul_eq_zero.mp (show ((p x:ℂ) - 1) * (∫ y, (p y:ℂ) ∂product I) = 0 by
      rw [sub_mul,one_mul,he,sub_self])).resolve_left hx'

end Current

end XY

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
