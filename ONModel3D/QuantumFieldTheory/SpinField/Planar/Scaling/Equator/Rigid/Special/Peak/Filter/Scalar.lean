module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Normal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Transfer

/-! The centered scalar wall estimate holds on all sufficiently large
scales. The mirror shift is chosen after the wall multiplier. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter

open Filter NonGaussian
open Stress.Fixed Stress.Fixed.Construction.Mesh

variable {ν : Grid.Law}

private theorem absorb {K B U A M : ℝ} (hB : 0 < B) (hU : 0 ≤ U)
    (h : K * (5^(7:ℝ)+1) ≤ B) :
    K * ((5^(7:ℝ) * U + 0) * B^(-7:ℝ) + (B^(-7:ℝ)*U + A*M)) ≤
      B^(-6:ℝ) * U + K*A*M := by
  have he : B * B^(-7:ℝ) = B^(-6:ℝ) := by
    rw [show (-6:ℝ) = 1 + -(7:ℝ) by norm_num, Real.rpow_add hB, Real.rpow_one]
  calc
    _ = K * (5^(7:ℝ)+1) * (B^(-7:ℝ)*U) + K*A*M := by ring
    _ ≤ B * (B^(-7:ℝ)*U) + K*A*M :=
      add_le_add (mul_le_mul_of_nonneg_right h (by positivity)) le_rfl
    _ = _ := by rw [← mul_assoc B, he]

/-- The coefficient of the gradient is uniform in the reading.
No internal or spatial symmetry of the scalar is required. -/
theorem scalar (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∀ᶠ B : ℝ in atTop, ∃ C > (0:ℝ), ∀ᶠ s : ℝ in atTop,
      ∀ X, Reading ν (s/2) X →
        prediction X ⌊B*s⌋₊ ≤ B ^ (-6 : ℝ) * prediction X ⌊s⌋₊ + C * m s (grad s X) := by
  obtain ⟨K,hK,hk⟩ := bridge hν ht (by norm_num : (0:ℝ) ≤ 7)
  filter_upwards [eventually_ge_atTop 10, eventually_ge_atTop (K * (5^(7:ℝ)+1))] with B hB hB'
  have h₀ : 0 < B := by linarith only [hB]
  obtain ⟨A,hA,ha⟩ := mirror_small hν ht (Real.rpow_pos_of_pos h₀ (-7))
  refine ⟨K*A,mul_pos hK hA,?_⟩
  filter_upwards [hk, eventually_ge_atTop 2] with s hs hs' X hX
  have hx := hX.mono (show s/2 ≤ s by linarith only [hs'])
  have hu := prediction_nonneg X ⌊s⌋₊
  have hv := m_nonneg s (grad s X)
  have he := hs X hx 5 (by decide) B (by norm_num; exact hB) 0
    (B^(-7:ℝ)*prediction X ⌊s⌋₊ + A*m s (grad s X)) le_rfl (by positivity) (fun q hq _ => by
      rw [zero_mul, zero_add]
      exact ha s hs' X hX q (by omega))
  rw [Nat.cast_ofNat] at he
  exact he.trans (absorb h₀ hu hB')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter
end
