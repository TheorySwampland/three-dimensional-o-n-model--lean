module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Occupation.Operator

/-! Linear first-step recursion. The antisymmetric difference represents
a transverse leg, so its terminal derivative cancels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Occupation

open Sector

variable {I E : Type} [DecidableEq I]

def stay (a : I) (q : I → ℝ) : C(I → ℝ,ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∫ t in (0:ℝ)..q a, f (Function.update q a t)
  map_add' f h := intervalIntegral.integral_add
    ((f.continuous.comp (continuous_section q a)).intervalIntegrable _ _)
    ((h.continuous.comp (continuous_section q a)).intervalIntegrable _ _)
  map_smul' _ _ := intervalIntegral.integral_const_mul _ _

variable [Fintype I] [Fintype E] (g : Graph I E)

def Equation (T : Table I) : Prop :=
  ∀ (a : I) (p n : I → ℕ) (q : I → ℝ), 0 ≤ q →
    active a T p n q = stay a q (close a T p n) +
      ∑ j, g.jump a j * stay a q (active j T p n)

def base : Table I := fun p n => ⟨fun q => tagged g q p n,continuous_tagged g p n⟩

omit [DecidableEq I] in
theorem base_comm (p n : I → ℕ) : base g p n = base g n p := by
  ext q
  change tagged g q p n = tagged g q n p
  rw [tagged_eq,tagged_eq,residual_comm]

theorem base_positive_step (a : I) (p n : I → ℕ) {q : I → ℝ} (hq : 0 ≤ q) :
    base g (p + unit a) n q =
      n a * stay a q (base g p (n - unit a)) +
        ∑ j, g.jump a j * stay a q (base g (p + unit j) n) :=
  tagged_step g q hq p n a

theorem base_equation : Equation g (base g) := by
  intro a p n q hq
  have hm : base g p (n + unit a) q = p a * stay a q (base g (p - unit a) n) +
      ∑ j, g.jump a j * stay a q (base g p (n + unit j)) := by
    rw [base_comm,base_positive_step g a n p hq,base_comm g n (p - unit a)]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => by rw [base_comm g (n + unit j)])
  unfold active close
  simp only [ContinuousMap.add_apply,map_add,map_smul,smul_eq_mul,mul_add,
    Finset.sum_add_distrib,base_positive_step g a p n hq,hm]
  ring

variable {g} {T : Table I}

theorem Equation.diff (h : Equation g T) (x : I) : Equation g (Occupation.diff x T) := by
  intro a p n q hq
  simp only [active_diff,close_diff,ContinuousMap.sub_apply,map_sub,mul_sub,
    Finset.sum_sub_distrib]
  rw [h a _ _ q hq,h a _ _ q hq]
  ring

theorem Equation.mark (h : Equation g T) (x : I) : Equation g (Occupation.mark x T) := by
  intro a p n q hq
  have hd := (h.diff x).diff x
  simp only [active_mark,close_mark,ContinuousMap.add_apply,ContinuousMap.smul_apply,map_add,
    map_smul,smul_eq_mul,mul_add,Finset.sum_add_distrib]
  rw [h a _ _ q hq,hd a _ _ q hq]
  simp_rw [mul_left_comm (g.jump a _) (1/2:ℝ),← Finset.mul_sum]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Occupation
end
