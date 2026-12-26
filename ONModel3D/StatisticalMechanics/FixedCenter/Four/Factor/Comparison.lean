module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Factor.Charge
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Factor.Product

/-! The signed two-point bounds imply the harmonic covariance estimate.
This step uses the first two rows for both choices of the charge sign. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Factor

open LeeYang Set

private theorem difference_le {M K z s : ℝ} (hs : |s| = 1) (hz : |z-M*M| ≤ K) :
    |M*(s*M) - (s*z-K)| ≤ 2*K := by
  have hk := (abs_nonneg _).trans hz
  rw [show M*(s*M) - (s*z-K) = K-s*(z-M*M) by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, hs, one_mul, abs_of_nonneg hk]
  linarith only [hz]

variable {I : Type} [Fintype I] {N : ℕ+} {a b : Fin N} {H : (I → Spin N) → ℝ}
  {i j : I} {M : ℝ}

private theorem comparison_signed (hH : Admits b H) (hab : a ≠ b) (hm : 0 < M)
    (hi : mean H (fun σ => (σ i).val a) = M)
    (hj : mean H (fun σ => (σ j).val a) = M)
    (ha : mean H (fun σ => Five.Harmonic.second a b (σ i)) ∈ Icc 0 (M^2))
    (hb : mean H (fun σ => Five.Harmonic.second a b (σ j)) ∈ Icc 0 (M^2))
    (hc : |covariance H (fun σ => (σ i).val a) (fun σ => (σ j).val a)| ≤
      mean H (fun σ => (σ i).val b * (σ j).val b)) {s : ℝ} (hs : |s| = 1) :
    let K := mean H (fun σ => (σ i).val b * (σ j).val b)
    |mixed H (leg a b i 1) (leg a b j s) 2 2 -
      mean H (fun σ => Five.Harmonic.second a b (σ i)) *
      mean H (fun σ => Five.Harmonic.second a b (σ j))| ≤ 176*(M^2*K+K^2) := by
  have : Nonempty I := ⟨i⟩
  intro K
  obtain ⟨u,hu,he⟩ := exists_leg hab i abs_one
  obtain ⟨v,hv,hf⟩ := exists_leg hab j hs
  obtain ⟨h₁,h₃⟩ := mixed_rows hH hu hv he hf
  have h₂ := (mixed_rows hH hv hu hf he).1
  simp only [mixed_swap H (leg a b i 1) (leg a b j s)] at h₂
  obtain ⟨hx,hy⟩ := mixed_leg H a b i j s
  obtain ⟨hA,hB⟩ := mixed_second H a b i j hs
  rw [covariance, hi, hj] at hc
  have hK : 0 ≤ K := (abs_nonneg _).trans hc
  have hz := difference_le hs hc
  rw [← mixed_pair hH.1 a b i j s] at hz
  rw [hi] at hx
  rw [hj] at hy
  simp only [hx,hy,hA,hB] at h₁ h₂ h₃
  have hys : |s*M| = M := by rw [abs_mul, hs, one_mul, abs_of_pos hm]
  refine (fourth h₁ h₂ h₃ hm (abs_of_pos hm) hys ha hb hz).trans ?_
  linarith only [mul_nonneg (sq_nonneg M) hK]

theorem comparison (hH : Admits b H) (hab : a ≠ b) (hm : 0 < M)
    (hi : mean H (fun σ => (σ i).val a) = M)
    (hj : mean H (fun σ => (σ j).val a) = M)
    (ha : mean H (fun σ => Five.Harmonic.second a b (σ i)) ∈ Icc 0 (M^2))
    (hb : mean H (fun σ => Five.Harmonic.second a b (σ j)) ∈ Icc 0 (M^2))
    (hc : |covariance H (fun σ => (σ i).val a) (fun σ => (σ j).val a)| ≤
      mean H (fun σ => (σ i).val b * (σ j).val b)) :
    let K := mean H (fun σ => (σ i).val b * (σ j).val b)
    |covariance H (fun σ => Five.Harmonic.second a b (σ i))
      (fun σ => Five.Harmonic.second a b (σ j))| ≤ 176*(M^2*K+K^2) := by
  have h₁ := comparison_signed hH hab hm hi hj ha hb hc abs_one
  have h₂ := comparison_signed hH hab hm hi hj ha hb hc (by simp : |(-1:ℝ)| = 1)
  have he := mixed_add hH.1 a b i j
  intro K
  simp only [covariance]
  unfold K
  exact abs_le.mpr ⟨by linarith only [he,(abs_le.mp h₁).1,(abs_le.mp h₂).1],
    by linarith only [he,(abs_le.mp h₁).2,(abs_le.mp h₂).2]⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Factor
end
