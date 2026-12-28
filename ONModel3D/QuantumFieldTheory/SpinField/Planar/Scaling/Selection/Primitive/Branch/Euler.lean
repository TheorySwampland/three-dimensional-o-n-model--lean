module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Branch.Line

/-! Pullback of the controlled observations to a parameter family.
The multivariate Euler equation is detected by the linear arcs in
the parameter variables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Branch

open MvPowerSeries Selection.Terminal
open UniqueCFT.Rigidity.Approx (Conv)

variable {β : Type} [Fintype β]

def euler (p : MvPowerSeries β ℂ) := ∑ i, pderiv i p * X i

omit [Fintype β] in
private theorem single_euler (p : MvPowerSeries β ℂ) (d : β →₀ ℕ) (i : β) :
    coeff d (pderiv i p * X i) = (d i : ℂ) * coeff d p := by
  classical
  rw [X,coeff_mul_monomial]
  by_cases h : Finsupp.single i 1 ≤ d
  · have hd : 1 ≤ d i := Finsupp.single_le_iff.mp h
    rw [ite_eq_left h,mul_one,coeff_pderiv,tsub_add_cancel_of_le h,Finsupp.tsub_apply,
      Finsupp.single_eq_same,← Nat.cast_succ,show (d i - 1).succ = d i by omega,mul_comm]
  have hz : d i = 0 := Nat.eq_zero_of_not_pos fun hp => h (Finsupp.single_le_iff.mpr hp)
  rw [ite_eq_right h,hz,Nat.cast_zero,zero_mul]

theorem coeff_euler (p : MvPowerSeries β ℂ) (d : β →₀ ℕ) :
    coeff d (euler p) = (d.degree:ℂ) * coeff d p := by
  rw [euler,map_sum,Finsupp.degree_eq_sum,Nat.cast_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => single_euler p d i

theorem euler_conv {p : MvPowerSeries β ℂ} (hp : Conv p) : Conv (euler p) :=
  Conv.sum _ fun i _ => (hp.pderiv i).mul (Conv.X i)

theorem euler_line (p : MvPowerSeries β ℂ) (w : β → ℂ) :
    line w (euler p) = PowerSeries.X * PowerSeries.derivative (line w p) := by
  rw [euler,map_sum,derivative_arc _ (line_local w),Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul,line_X,PowerSeries.derivative_C_mul_X]
  ac_rfl

variable {ι α : Type} [Fintype ι] {F : ι → MvPowerSeries ι ℂ}
    {T : Observation ι α} {p : α → MvPowerSeries ι ℂ}

theorem euler_pullback (A : MvPowerSeries ι ℂ →ₐ[ℂ] MvPowerSeries β ℂ)
    (ha : IsLocalHom A) (hf : ∀ i, A (F i) = 0)
    (hp : ∀ z, ∀ a : Stationary F, a.val (p z) = T.lift a.val z)
    (z : α) :
    euler (A (p z)) = ∑ i, A (p (T.shift z i)) * euler (A (X i)) := by
  apply line_ext
  intro w
  have hl := line_local w
  let a : Stationary F := ⟨(line w).comp A,⟨fun x hx => isUnit_of_map_unit A x
    (isUnit_of_map_unit (line w) _ hx)⟩,fun i => by rw [AlgHom.comp_apply,hf,map_zero]⟩
  have he (q : α) : line w (A (p q)) = T.lift a.val q := hp q a
  rw [euler_line,he,(T.controlled a.val).2,Finset.mul_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul,euler_line,he,mul_left_comm]
  rfl

theorem constant_pullback (A : MvPowerSeries ι ℂ →ₐ[ℂ] MvPowerSeries β ℂ)
    (ha : IsLocalHom A) (hf : ∀ i, A (F i) = 0)
    (hp : ∀ z, ∀ a : Stationary F, a.val (p z) = T.lift a.val z)
    (z : α) : constantCoeff (A (p z)) = T.seed z := by
  let w := (0 : β → ℂ)
  have hl := line_local w
  let a : Stationary F := ⟨(line w).comp A,⟨fun x hx => isUnit_of_map_unit A x
    (isUnit_of_map_unit (line w) _ hx)⟩,fun i => by rw [AlgHom.comp_apply,hf,map_zero]⟩
  have he : line w (A (p z)) = T.lift a.val z := hp z a
  have hz := congrArg PowerSeries.constantCoeff he
  rw [(T.controlled a.val).1] at hz
  have hm (x : MvPowerSeries β ℂ) : PowerSeries.constantCoeff (line w x) = constantCoeff x := by
    have hx : constantCoeff (x-C (constantCoeff x)) = 0 := by
      rw [map_sub,constantCoeff_C,sub_self]
    have hv : PowerSeries.constantCoeff (line w (x-C (constantCoeff x))) = 0 := by
      unfold line
      rw [substAlgHom_apply]
      exact constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero (line_zero w))
        (line_zero w) hx
    rw [map_sub,map_sub,show line w (C (constantCoeff x)) =
      PowerSeries.C (constantCoeff x) from (line w).commutes _,PowerSeries.constantCoeff_C,
      sub_eq_zero] at hv
    exact hv
  exact (hm _).symm.trans hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Branch
end
