module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Plain

/-! The one mark form after removal of one positive leg. The remaining form is semidefinite, so the exchange of one terminal leg for another is controlled by the defect of the two terminal legs alone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order

open Bridge Bridge.Chain
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] (g : Bridge.Graph I E)
  {q u v w f κ : I → ℝ} {x : I}

omit [DecidableEq I] in
theorem near_add (q : I → ℝ) (x : I) (v w : I → ℝ) :
    near g q x (v+w) = near g q x v + near g q x w := by
  simp only [near,Pi.add_apply,add_mul,Finset.sum_add_distrib]

omit [DecidableEq I] in
theorem near_smul (q : I → ℝ) (x : I) (c : ℝ) (v : I → ℝ) :
    near g q x (c • v) = c * near g q x v := by
  simp only [near,Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum]

omit [DecidableEq I] in
theorem near_nonneg (hv : 0 ≤ v) (x : I) : 0 ≤ near g q x v :=
  Finset.sum_nonneg fun y _ => mul_nonneg (hv y) (response_nonneg ..)

omit [DecidableEq I] in
theorem cross_comm (q : I → ℝ) (x : I) (v w : I → ℝ) : cross g q x v w = cross g q x w v := by
  rw [cross,cross,Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by
    rw [pairResponse_comm,mul_comm (v z)]

omit [DecidableEq I] in
theorem cross_add (q : I → ℝ) (x : I) (u v w : I → ℝ) :
    cross g q x (u+v) w = cross g q x u w + cross g q x v w := by
  simp only [cross,Pi.add_apply,add_mul,Finset.sum_add_distrib,add_div]

omit [DecidableEq I] in
theorem cross_smul (q : I → ℝ) (x : I) (c : ℝ) (v w : I → ℝ) :
    cross g q x (c • v) w = c * cross g q x v w := by
  simp only [cross,Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum,mul_div_assoc]

omit [DecidableEq I] in
theorem cross_nonneg (hq : 0 ≤ q) (hv : 0 ≤ v) (hw : 0 ≤ w) (x : I) : 0 ≤ cross g q x v w :=
  div_nonneg (Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun z _ =>
    mul_nonneg (mul_nonneg (hv y) (hw z)) (pairResponse_nonneg g hq ..)) zero_le_two

/-- The leg v after removal of its part along κ at the marked site. -/
def lean (q : I → ℝ) (x : I) (κ v : I → ℝ) : I → ℝ :=
  near g q x κ • v + (-near g q x v) • κ

omit [DecidableEq I] in
theorem near_lean (κ v : I → ℝ) : near g q x (lean g q x κ v) = 0 := by
  rw [lean,near_add,near_smul,near_smul]
  ring

omit [DecidableEq I] in
theorem cross_lean (κ v w : I → ℝ) :
    cross g q x (lean g q x κ v) (lean g q x κ w) =
      near g q x κ^2 * cross g q x v w - near g q x κ * near g q x w * cross g q x κ v -
      near g q x v * (near g q x κ * cross g q x κ w - near g q x w * cross g q x κ κ) := by
  have h (a : I → ℝ) : cross g q x a (lean g q x κ w) =
      near g q x κ * cross g q x a w - near g q x w * cross g q x κ a := by
    rw [cross_comm,lean,cross_add,cross_smul,cross_smul,cross_comm g q x w a]
    ring
  rw [show lean g q x κ v = near g q x κ • v + (-near g q x v) • κ from rfl,cross_add,cross_smul,
    cross_smul,h,h]
  ring

/-- Semidefiniteness on the legs which miss the marked site. -/
theorem cross_nonpos (hq : 0 ≤ q) (hκ : 0 ≤ κ) (hp : 0 < near g q x κ) (hv : near g q x v = 0) :
    cross g q x v v ≤ 0 := by
  have h := plain g hq hκ v x
  rw [hv,mul_zero,zero_mul] at h
  exact nonpos_of_mul_nonpos_right h hp

theorem cross_cauchy (hq : 0 ≤ q) (hκ : 0 ≤ κ) (hp : 0 < near g q x κ)
    (hv : near g q x v = 0) (hw : near g q x w = 0) :
    cross g q x v w^2 ≤ cross g q x v v * cross g q x w w := by
  have h (s : ℝ) : cross g q x v v * (s*s) + 2 * cross g q x v w * s + cross g q x w w ≤ 0 := by
    have h := cross_nonpos g hq hκ hp (v := s • v + w) (by
      rw [near_add,near_smul,hv,hw,mul_zero,add_zero])
    rw [cross_add,cross_smul,cross_comm g q x v,cross_comm g q x w,cross_add,cross_add,cross_smul,
      cross_smul,cross_comm g q x w v] at h
    linarith only [h]
  have hd := discrim_le_zero_of_nonpos h
  rw [discrim] at hd
  linarith only [hd]

/-- The defect of a terminal leg against κ. It vanishes for two legs with a product limit. -/
def defect (q : I → ℝ) (x : I) (κ f : I → ℝ) : ℝ :=
  2 * near g q x κ * near g q x f * cross g q x κ f - near g q x κ^2 * cross g q x f f -
    near g q x f^2 * cross g q x κ κ

/-- Exchange of the terminal leg f for κ on the path from u, marked at x. -/
theorem exchange (hq : 0 ≤ q) (hu : 0 ≤ u) (hκ : 0 ≤ κ) (hp : 0 < near g q x κ) (f : I → ℝ) :
    (near g q x κ^2 * cross g q x u f - near g q x κ * near g q x f * cross g q x κ u -
      near g q x u * (near g q x κ * cross g q x κ f - near g q x f * cross g q x κ κ))^2 ≤
      2 * near g q x κ * near g q x u * cross g q x κ u * defect g q x κ f := by
  have h := cross_cauchy g hq hκ hp (near_lean g κ u) (near_lean g κ f)
  have hf := cross_nonpos g hq hκ hp (near_lean g (q := q) (x := x) κ f)
  rw [cross_lean] at h
  refine h.trans ?_
  have he : cross g q x (lean g q x κ f) (lean g q x κ f) = -defect g q x κ f := by
    rw [cross_lean,defect]
    ring
  rw [he] at hf ⊢
  rw [cross_lean]
  have h₁ := mul_nonneg (mul_nonneg (sq_nonneg (near g q x κ)) (cross_nonneg g hq hu hu x))
    (neg_nonpos.mp hf)
  have h₂ := mul_nonneg (mul_nonneg (sq_nonneg (near g q x u)) (cross_nonneg g hq hκ hκ x))
    (neg_nonpos.mp hf)
  linarith only [h₁,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
end
