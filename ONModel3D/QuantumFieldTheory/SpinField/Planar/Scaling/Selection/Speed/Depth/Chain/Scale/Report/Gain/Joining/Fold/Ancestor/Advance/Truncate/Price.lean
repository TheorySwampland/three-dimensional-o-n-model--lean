module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Common
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Collect the neighboring discounts and the polynomial losses of the two scalar
readings. Each half-rate attaches to a single operator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Advance.Truncate

open Real Meet.Green

theorem near {γ : ℝ} (hγ : 0 < γ) {i R : ℕ} :
    discount γ ((i:ℤ)-R) ≤ exp γ*discount γ (((i:ℤ)+1)-R) :=
  discount_near hγ.le (by omega)

def price (k : ℕ) (B C V γ : ℝ) :=
  ((k:ℝ)+1)*B*exp (γ/2) + C + ((k:ℝ)+1)*B*V

theorem combine {B C V H E γ : ℝ} (hB : 1 ≤ B) (hC : 0 < C)
    (hV : 0 < V) (hH : 0 ≤ H) (hE : 0 ≤ E) (hγ : 0 < γ) (i R M k a b : ℕ) :
    ((k:ℝ)+1)*(B*discount (γ/2) ((i:ℤ)-R)*(1+M)^a*H) +
      C*discount γ (((i:ℤ)+1)-R)*E +
      ((k:ℝ)+1)*(B*discount (γ/2) (((i:ℤ)+1)-R)*(1+M)^a*
        (V*discount (γ/2) (((i:ℤ)+1)-R)*(1+M)^b*H)) ≤
      price k B C V γ * discount γ (((i:ℤ)+1)-R) * (1+M)^(a+b)*(H+E) := by
  let d := discount (γ/2) (((i:ℤ)+1)-R)
  have h₁ : 1 ≤ d := discount_one (half_pos hγ).le _
  have h₂ : discount γ (((i:ℤ)+1)-R) = d*d := by
    unfold d discount
    rw [← Real.exp_add]
    congr 1
    ring
  have h₃ : discount (γ/2) ((i:ℤ)-R) ≤ exp (γ/2) * (d*d) :=
    (near (half_pos hγ)).trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_right (zero_le_one.trans h₁) h₁) (exp_pos _).le)
  rw [h₂]
  let U := (d*d)*(1+(M:ℝ))^(a+b)
  have hd := zero_lt_one.trans_le h₁
  have hb := zero_lt_one.trans_le hB
  have ht : 1 ≤ 1+(M:ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hz : 0 ≤ U := by unfold U; positivity
  have hm : discount (γ/2) ((i:ℤ)-R)*(1+M)^a ≤ exp (γ/2)*U := by
    unfold U
    rw [← mul_assoc]
    exact mul_le_mul h₃ (pow_le_pow_right₀ ht (Nat.le_add_right _ _)) (by positivity)
      (by positivity)
  have hh : d*d ≤ U := le_mul_of_one_le_right (by positivity) (one_le_pow₀ ht)
  have hv : ((k:ℝ)+1)*(B*d*(1+M)^a*(V*d*(1+M)^b*H)) = ((k:ℝ)+1)*B*V*U*H := by
    unfold U
    rw [pow_add]
    ring
  rw [hv,price,mul_assoc _ (d*d) ((1+(M:ℝ))^(a+b))]
  change _ ≤ _ * U * (H+E)
  have he : 0 ≤ ((k:ℝ)+1)*B*exp (γ/2)*U*E := by positivity
  have he' : 0 ≤ ((k:ℝ)+1)*B*V*U*E := by positivity
  have he'' : 0 ≤ C*U*H := by positivity
  linarith only [he,he',he'',mul_le_mul_of_nonneg_left hm
    (show 0 ≤ ((k:ℝ)+1)*B*H by positivity),
    mul_le_mul_of_nonneg_left hh (show 0 ≤ C*E by positivity)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Advance.Truncate
end
