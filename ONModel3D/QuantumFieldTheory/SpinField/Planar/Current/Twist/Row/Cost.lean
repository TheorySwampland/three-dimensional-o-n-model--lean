module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Layer

/-! Local charges and the cost of replacing a larger ball by a cover of
small balls. All bounds are independent of the ambient number of sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row

open StatisticalMechanics.Susceptibility.Average

def cost (L : ℕ) : ℝ := Real.exp L * (2*(L:ℝ)+1)^3

theorem cost_pos (L : ℕ) : 0 < cost L := by unfold cost; positivity

variable {V E : Type} [Fintype V] [DecidableEq V]

def Close (d : V → ℕ) (t L : ℕ) (S : V → Finset V) : Prop :=
  ∀ y, ((Finset.univ.filter fun z => y ∈ S z).card : ℝ) ≤ (2*(L:ℝ)+1)^3 * t^3 ∧
    ∀ z, y ∈ S z → d z ≤ d y + L*t

variable {a : ℝ} {L t : ℕ} {d : V → ℕ} {S : V → Finset V}

theorem Close.bound (h : Close d t L S) (ha : 0 ≤ a) (ht : a*t ≤ 1)
    {P : V → ℝ} (hP : ∀ y, 0 ≤ P y) :
    bill d a (fun z => ∑ y ∈ S z, P y) ≤ cost L * t^3 * bill d a P := by
  unfold bill
  have he (z : V) : ∑ y ∈ S z, P y = ∑ y, if y ∈ S z then P y else 0 := by
    rw [← Finset.sum_filter]
    simp
  simp only [he, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [← Finset.sum_filter]
  refine (Finset.sum_le_sum (fun z hz =>
    mul_le_mul_of_nonneg_right (weight_le ha ht ((h y).2 z (Finset.mem_filter.mp hz).2)) (hP y))).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hp := hP y
  have hw := weight_pos a (d y)
  refine (mul_le_mul_of_nonneg_right (h y).1 (by positivity)).trans_eq ?_
  unfold cost
  ring

variable [Fintype E] (R : Rotor V E) (x : V)

def due (C : ℝ) (y : V) : ℝ := (if y = x then R.M x 1 else 0) + C * endpoint R x y 1

theorem due_nonneg {C : ℝ} (hC : 0 ≤ C) (y : V) : 0 ≤ due R x C y := by
  refine add_nonneg ?_ (mul_nonneg hC (endpoint_nonneg R zero_le_one _ _))
  split
  · exact R.M_nonneg _ _
  · exact le_rfl

theorem due_sum (C : ℝ) (A : Finset V) :
    ∑ y ∈ A, due R x C y = (if x ∈ A then R.M x 1 else 0) + C * mass R A x 1 := by
  rw [mass_eq]
  simp only [due, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mul_sum]

theorem due_bill (hx : d x = 0) (a C : ℝ) :
    bill d a (due R x C) = R.M x 1 + C * bill d a (fun y => endpoint R x y 1) := by
  simp only [bill, due, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, hx, weight_zero, one_mul]
  rw [Finset.mul_sum]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row
end
