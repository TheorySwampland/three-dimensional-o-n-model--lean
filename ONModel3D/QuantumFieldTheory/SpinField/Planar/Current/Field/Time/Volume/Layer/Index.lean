module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Layer.Decay

/-! Choose one layer for the small set and a possibly deeper
one for the rejected points. A spare power absorbs the weight
cap before the choice of the radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Layer

variable {i j k b t t₀ : ℕ} {K U W N G X Y γ κ : ℝ}

theorem exponent (hκ : 0 < κ) : ∃ b ≥ (1:ℕ), 2 ≤ (b:ℝ) * κ := by
  obtain ⟨b,hb⟩ := exists_nat_ge (max 1 (2/κ))
  exact ⟨b,Nat.one_le_cast.mp ((le_max_left ..).trans hb),
    (div_le_iff₀ hκ).mp ((le_max_right ..).trans hb)⟩

theorem index (hb : 1 ≤ b) (hjk : j ≤ k)
    (he : K = (2:ℝ)^k / 2^j) (h₀ : (2:ℝ)^t₀ ≤ K)
    (hgap : (2:ℝ)^i * K^(b+1) ≤ (2:ℝ)^k) :
    ∃ t : ℕ, t₀ ≤ t ∧ t ≤ k-i ∧ (2:ℝ)^t = K^b := by
  have hk : 1 ≤ K := (one_le_pow₀ one_le_two).trans h₀
  have h : K = (2:ℝ)^(k-j) := by
    rw [he,div_eq_iff (by positivity),← pow_add,Nat.sub_add_cancel hjk]
  refine ⟨(k-j)*b,?_,?_,by rw [pow_mul,h]⟩
  · exact (pow_le_pow_iff_right₀ (one_lt_two : (1:ℝ)<2)).mp
      (by rw [pow_mul,← h]; exact h₀.trans (le_self_pow₀ hk (by omega)))
  have ht : (2:ℝ)^(i+(k-j)*b) ≤ (2:ℝ)^k := by
    rw [pow_add,pow_mul,← h]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hk (Nat.le_succ b)) (by positivity)).trans hgap
  have hl := (pow_le_pow_iff_right₀ one_lt_two).mp ht
  omega

theorem size (hγ : γ ≤ 1) (hW : 1 ≤ W) (hn : 0 ≤ N)
    (hk : 1 ≤ K) (hu : U ≤ K) (ht : (2:ℝ)^t = K^b) :
    N * U / K^(b+1) ≤ W * N * ((2:ℝ)^t)^(-γ) := by
  have hK := zero_lt_one.trans_le hk
  have hh : (K^b)⁻¹ ≤ (K^b)^(-γ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hk) (neg_le_neg hγ)
  rw [ht]
  calc
    _ ≤ N * K / K^(b+1) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu hn) (by positivity)
    _ = N * (K^b)⁻¹ := by rw [pow_succ]; field_simp
    _ ≤ _ := mul_le_mul (le_mul_of_one_le_left hn hW) hh (by positivity)
      (mul_nonneg (zero_le_one.trans hW) hn)

theorem discount (hκ : 0 < κ) (hb : 2 ≤ (b:ℝ)*κ) (hG : 0 ≤ G) (hy : 0 ≤ Y)
    (hk : 1 ≤ K) (ht : K^b ≤ (2:ℝ)^t) (h : X ≤ G * K^2 * Y) :
    ((2:ℝ)^t)^(-κ) * X ≤ G * Y := by
  have hl := Real.rpow_le_rpow_of_exponent_le hk hb
  rw [Real.rpow_two,Real.rpow_natCast_mul (zero_le_one.trans hk)] at hl
  have hm := hl.trans (Real.rpow_le_rpow (by positivity) ht hκ.le)
  rw [Real.rpow_neg (by positivity),inv_mul_le_iff₀ (by positivity),mul_left_comm]
  exact h.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hG) hy).trans_eq
    (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Layer
end
