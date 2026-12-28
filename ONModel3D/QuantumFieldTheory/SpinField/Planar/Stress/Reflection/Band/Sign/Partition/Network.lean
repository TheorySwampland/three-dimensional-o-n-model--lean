module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Path.System

/-! # One open connection and the compatible sign assignments -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Sign.Partition

open Critical.AxialComparison Construction Construction.WallGate
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open StatisticalMechanics StatisticalMechanics.PhaseDiagram Filter MeasureTheory NonGaussian
open Band.Path
open Classical

variable {V E : Type}

theorem sign_flip (b : Bool) : sign (!b) = -sign b := by cases b <;> simp [sign]

theorem inactive_zero [Fintype V] {g : Network V E} {x y : V} {w : E → Bool}
    (h : ¬g.Linked w x y) :
    (∑ τ, if g.Aligned w τ then sign (τ x) * sign (τ y) else 0) = 0 := by
  let F (τ) := if g.Aligned w τ then sign (τ x) * sign (τ y) else 0
  have ha (τ) : F (g.flip w x τ) = -F τ := by
    simp only [F, Network.aligned_flip]
    by_cases he : g.Aligned w τ
    · simp only [ite_eq_left he, Network.flip, Network.Linked.refl, ite_eq_right h,
        ite_true, sign_flip, neg_mul]
    · simp only [ite_eq_right he, neg_zero]
  have hm := Equiv.sum_comp (g.flip_twice w x).toPerm F
  change (∑ τ, F (g.flip w x τ)) = ∑ τ, F τ at hm
  simp only [ha, Finset.sum_neg_distrib] at hm
  change (∑ τ, F τ) = 0
  linarith

theorem one_number [Fintype V] (g : Network V E) (x y : V) (w : E → Bool) :
    g.number w [(x,y)] =
      ∑ τ, if g.Aligned w τ then sign (τ x) * sign (τ y) else 0 := by
  rw [Network.number]
  by_cases h : g.Linked w x y
  · rw [ite_eq_left (Network.pairs_one.mpr h), Network.multiplicity]
    refine Finset.sum_congr rfl fun τ _ => ?_
    by_cases ht : g.Aligned w τ
    · rw [ite_eq_left ht, ite_eq_left ht, h τ ht]
      cases τ y <;> simp [sign]
    · simp only [ite_eq_right ht]
  · rw [ite_eq_right (mt Network.pairs_one.mp h), inactive_zero h]

def constrained (J : ℝ) (a b w : Bool) : ℝ :=
  if w = true → a = b then edge J w else 0

theorem constrained_sum (J : ℝ) (a b : Bool) :
    (∑ w, constrained J a b w) = Real.exp (J * (sign a * sign b)) := by
  rw [Fintype.sum_bool]
  cases a <;> cases b <;> simp [constrained, edge, sign]

variable [Fintype E] [DecidableEq E] (g : Network V E)

omit [DecidableEq E] in
theorem product_constrained (J : E → ℝ) (τ : V → Bool) (w : E → Bool) :
    (∏ e, constrained (J e) (τ (g.left e)) (τ (g.right e)) (w e)) =
      if g.Aligned w τ then ∏ e, edge (J e) (w e) else 0 := by
  by_cases h : g.Aligned w τ
  · rw [ite_eq_left h]
    exact Finset.prod_congr rfl fun e _ => ite_eq_left (h e)
  · rw [ite_eq_right h]
    obtain ⟨e, he⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ e) (ite_eq_right he)

def factor (J : E → ℝ) (τ : V → Bool) : ℝ :=
  Real.exp (∑ e, J e * (sign (τ (g.left e)) * sign (τ (g.right e))))

theorem sum_constrained (J : E → ℝ) (τ : V → Bool) :
    (∑ w, if g.Aligned w τ then ∏ e, edge (J e) (w e) else 0) = factor g J τ := by
  simp only [← product_constrained, factor, Real.exp_sum, ← constrained_sum, Fintype.prod_sum]

variable [Fintype V]

theorem sum_signs (J : E → ℝ) (p : List (V × V)) (f : (V → Bool) → ℝ)
    (he : ∀ w, g.number w p = ∑ τ, if g.Aligned w τ then f τ else 0) :
    g.partition J p = ∑ τ, factor g J τ * f τ := by
  simp only [Network.partition, he, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← sum_constrained, Finset.sum_mul]
  simp only [ite_mul, mul_ite, mul_zero, zero_mul]

theorem empty (J : E → ℝ) : g.partition J [] = ∑ τ, factor g J τ := by
  simpa only [mul_one] using sum_signs g J [] (fun _ => 1)
    (fun w => by simp [Network.number, Network.Pairs, Network.multiplicity])

theorem one (J : E → ℝ) (x y : V) :
    g.partition J [(x,y)] = ∑ τ, factor g J τ * (sign (τ x) * sign (τ y)) :=
  sum_signs g J [(x,y)] _ (one_number g x y)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Sign.Partition
end
