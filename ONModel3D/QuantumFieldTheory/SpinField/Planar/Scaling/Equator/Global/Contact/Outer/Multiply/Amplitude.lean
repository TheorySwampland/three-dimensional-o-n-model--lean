module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Fit
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Channel.Transfer.Gram

/-! Fit the true amplitude against a label-conditional redraw. Every
coefficient column costs at most the overall mass of its ring cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Clamp

open Matrix

variable {X I : Type} [Fintype X] [Fintype I] {r : ℝ}

variable [DecidableEq I] {Y : Type} [Fintype Y]
    {p : Matrix X Y ℝ} {m : X → ℝ} {d : ℝ}

omit [Fintype I] [Fintype Y] in
def column (m : X → ℝ) (a : X → I) (p : Matrix X Y ℝ) (y : Y) (i : I) : ℝ :=
  Real.sqrt (mass (p.col y) a i / mass m a i)

omit [Fintype I] in
theorem column_bound (hp : ∀ x y, 0 ≤ p x y) (hm : ∀ x, 0 ≤ m x)
    (hd : 0 ≤ d) (ht : ∀ x, ∑ y, p x y = d*m x) (a : X → I) (i : I) :
    (∑ y, (column m a p y i)^2) ≤ d := by
  have he : ∑ y, mass (p.col y) a i = d * mass m a i := by
    rw [mass,Finset.mul_sum]
    simp only [mass,Matrix.col_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => by by_cases h : a x = i <;> simp [h,ht]
  have h₀ (y) : 0 ≤ mass (p.col y) a i / mass m a i :=
    div_nonneg (mass_nonneg (fun x => hp x y) a i) (mass_nonneg hm a i)
  simp_rw [column,Real.sq_sqrt (h₀ _)]
  rw [← Finset.sum_div, he]
  by_cases h : mass m a i = 0
  · simpa only [h,div_zero] using hd
  exact (mul_div_cancel_right₀ d h).le

omit [Fintype Y] in
theorem wave_column (hm : ∀ x, 0 ≤ m x) (a : X → I) (p : Matrix X Y ℝ)
    (y : Y) (x : X) :
    (wave m a *ᵥ column m a p y) x =
      Real.sqrt (m x / mass m a (a x) * mass (p.col y) a (a x)) := by
  simp only [mulVec,dotProduct,wave_apply,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,
    ite_true,column]
  rw [← Real.sqrt_mul (hm x), ← mul_div_assoc, div_mul_eq_mul_div]

theorem vacuum_bound (hp : ∀ x y, 0 ≤ p x y) (hm : ∀ x, 0 ≤ m x)
    (hd : 0 ≤ d) (ht : ∀ x, ∑ y, p x y = d*m x) (a : X → I) (hr : 0 < r) :
    (∑ y, ∑ x, (Real.sqrt (p x y) - (clamp m a r *ᵥ (fun u => Real.sqrt (p u y))) x)^2) ≤
      (∑ y, ∑ x, |p x y - m x / mass m a (a x) * mass (p.col y) a (a x)|) +
        r * (Fintype.card I * d) := by
  refine (Finset.sum_le_sum fun y _ => fit hm hr a (fun u => Real.sqrt (p u y))
    (column m a p y)).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  apply add_le_add
  · refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun x _ => ?_
    rw [wave_column hm]
    exact Channel.sqrt_sub_sq (hp x y)
      (mul_nonneg (div_nonneg (hm _) (mass_nonneg hm a _))
        (mass_nonneg (fun u => hp u y) a _))
  apply mul_le_mul_of_nonneg_left _ hr.le
  rw [Finset.sum_comm]
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => column_bound hp hm hd ht a i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Clamp
end
