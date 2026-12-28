module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Cumulant.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Cumulant.Center

/-! Along a nonnegative real field the sum of the second cumulant
and one sixth of the fourth is at most twice the first. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Cumulant

open StatisticalMechanics LeeYang LayerBridge.Capacity

variable {V : Type} [Fintype V] {N : ℕ+} {i : Fin N}
  {H : (V → Spin N) → ℝ} {f : V → ℝ} {h : ℝ}

theorem direction (ha : Admits i H) (hf : ∀ x, 0 ≤ f x) (hh : 0 ≤ h) :
    let X := projection f i
    let K := fun σ => H σ + h * X σ
    let u := mean K X
    let v := mean K (fun σ => (X σ - u) ^ 2)
    let w := mean K (fun σ => (X σ - u) ^ 4)
    h ^ 2 * v + h ^ 4 * (w - 3 * v ^ 2) / 6 ≤ 2 * h * u := by
  intro X K u v w
  have hX : Continuous X := continuous_projection _ _
  have hK : Continuous K := ha.1.add (hX.const_mul h)
  have he : projection (fun x => h * f x) i = fun σ => h * X σ := by
    funext σ
    simp only [X,projection,Finset.mul_sum,mul_assoc]
  have hm (n : ℕ) :
      mean K (fun σ => (h * X σ)^n) = h^n * mean K (fun σ => X σ^n) := by
    simp only [mul_pow,mean_const_mul]
  have hb := bound ha (fun x => mul_nonneg hh (hf x))
  rw [he] at hb
  dsimp only at hb
  rw [show (fun σ => H σ + h * X σ) = K from rfl] at hb
  simp only [hm] at hb
  simp only [pow_one] at hb
  unfold w v u
  rw [centered hK hX,variance hK hX]
  linarith only [hb]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Cumulant
