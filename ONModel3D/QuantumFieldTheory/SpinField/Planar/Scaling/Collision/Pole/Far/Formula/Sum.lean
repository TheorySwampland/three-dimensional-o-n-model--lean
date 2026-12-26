module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Far.Definition

/-! Split the far normalization between the two copies according to
the number of their negative legs. The last coefficient of the
resulting triangular sum is one before the common prefactor. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole

open Collision.Ring (factor factor_mul factor_pos)

theorem sum_sub (Δ : ℝ) (a b c : ℕ → ℝ) (k : ℕ) :
    sum Δ (fun j => a j - b j) c k = sum Δ a c k - sum Δ b c k := by
  simp only [sum, mul_sub, sub_mul, Finset.sum_sub_distrib, sub_div]

theorem sum_const_mul (Δ t : ℝ) (a c : ℕ → ℝ) (k : ℕ) :
    sum Δ (fun j => t * a j) c k = t * sum Δ a c k := by
  simp only [sum, Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem sum_succ (Δ : ℝ) (a b : ℕ → ℝ) (k : ℕ) :
    sum Δ a b k = factor Δ 2 ^ (k+1) *
      ((∑ j ∈ Finset.range k, (k.choose j : ℝ) * ((k+1).choose (j+1) : ℝ) *
        a j * b (k-j)) + a k * b 0) / 2^(k+(k+1)) := by
  simp [sum, Finset.sum_range_succ]

theorem factor_half (Δ : ℝ) {R : ℝ} (hR : 0 < R) :
    factor Δ (R/2) = factor Δ R / factor Δ 2 := by
  rw [eq_div_iff (factor_pos Δ (by norm_num : (0:ℝ) < 2)).ne',
    ← factor_mul Δ (half_pos hR) (by norm_num), div_mul_cancel₀ R (by norm_num)]

@[expose] noncomputable def normalRatio (Γ : Ring.Gauge) (R : ℝ) (k : ℕ) :=
  (Γ.radial R / Γ.rate (R/2)) ^ (k+1)

theorem normalRatio_sum (Δ : ℝ) {R : ℝ} (hR : 0 < R) (a b : ℕ → ℝ) (k : ℕ) :
    normalRatio (Ring.homogeneous Δ) R k * sum 0 a b k = sum Δ a b k := by
  have he : factor Δ R / factor Δ (R/2) = factor Δ 2 := by
    rw [factor_half Δ hR,div_div_eq_mul_div,mul_div_cancel_left₀ _ (factor_pos Δ hR).ne']
  simp only [normalRatio,Ring.homogeneous,he,sum,show factor 0 2 = 1 by simp [factor],
    one_pow, one_mul, mul_div_assoc]

theorem sum_normalize_at (Γ : Ring.Gauge) {R : ℝ} (hR : 0 < R) (a b : ℕ → ℝ) (k : ℕ) :
    ((∑ j ∈ Finset.range (k+1), (k.choose j : ℝ) * ((k+1).choose (j+1) : ℝ) *
      a j * b (k-j)) / 2^(k+(k+1))) / Γ.rate (R/2) ^ (k+1) =
        normalRatio Γ R k * sum 0 (fun j => a j / Γ.radial R ^ (j+1)) (fun j => b j / Γ.radial R ^ j) k := by
  let c := Γ.radial R / Γ.rate (R/2)
  have hc : Γ.rate (R/2) = Γ.radial R / c := by
    unfold c
    rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ (Γ.positive hR).ne']
  have h₀ : factor 0 2 = 1 := by simp [factor]
  rw [hc,normalRatio]
  change _ = c^(k+1) * sum 0 _ _ k
  simp only [sum, h₀, one_pow,one_mul,Finset.mul_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  have he : Γ.radial R ^ (k+1) = Γ.radial R ^ (j+1) * Γ.radial R ^ (k-j) := by
    rw [← pow_add, show j+1+(k-j) = k+1 by omega]
  rw [div_pow, he]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

theorem sum_normalize (Δ : ℝ) {R : ℝ} (hR : 0 < R) (a b : ℕ → ℝ) (k : ℕ) :
    ((∑ j ∈ Finset.range (k+1), (k.choose j : ℝ) * ((k+1).choose (j+1) : ℝ) *
      a j * b (k-j)) / 2^(k+(k+1))) / factor Δ (R/2) ^ (k+1) =
        sum Δ (fun j => a j / factor Δ R ^ (j+1)) (fun j => b j / factor Δ R ^ j) k := by
  exact (sum_normalize_at (Ring.homogeneous Δ) hR a b k).trans (normalRatio_sum Δ hR _ _ k)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole
