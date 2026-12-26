module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Ratio.Line
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Switch.Result

/-! In each orientation of the second cosine, the direct pairing cancels
the product of means. The remaining pair has two legs crossing between
the two prescribed sites. The bound includes coincident sites. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Ratio

open NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open XY (fourier evaluation)
open XY.Current (cosineProduct fourier_product)

variable {I E : Type} [Fintype I] [Fintype E]

private theorem wick (g : Graph I E) (a b c d : I) {B : ℝ}
    (ha : response g 1 a d ≤ B) (hb : response g 1 b c ≤ B) :
    fourier g.charge g.coupling ((evaluation a / evaluation b) * (evaluation c / evaluation d)) ≤
      response g 1 a b * response g 1 c d + B ^ 2 := by
  have h := fourier_four_wick g g.nonneg a c b d
  rw [div_mul_div_comm]
  simp only [← response_one] at h
  rw [response_comm g 1 c b] at h
  exact h.trans (add_le_add le_rfl ((mul_le_mul ha hb (response_nonneg _ _ _ _)
    ((response_nonneg _ _ _ _).trans ha)).trans_eq (sq _).symm))

theorem cosine_bound (g : Graph I E) (a b c d : I) {B : ℝ}
    (hac : response g 1 a c ≤ B) (had : response g 1 a d ≤ B)
    (hbc : response g 1 b c ≤ B) (hbd : response g 1 b d ≤ B) :
    cosineProduct g.charge g.coupling (evaluation a / evaluation b) (evaluation c / evaluation d) -
      response g 1 a b * response g 1 c d ≤ B ^ 2 := by
  have h₁ := wick g a b c d had hbc
  have h₂ := wick g a b d c hac hbd
  rw [response_comm g 1 d c] at h₂
  rw [fourier_product,div_eq_mul_inv (evaluation a / evaluation b),inv_div]
  linarith only [h₁,h₂]

variable (g : Graph I E)

theorem covariance_le {u z : I → ℝ} (hu : 0 ≤ u) (hz : u ≤ z) (i j : I) {B : ℝ}
    (hB : ∀ a b : Bool, response (double g z (hu.trans hz)) 1 (a,i) (b,j) ≤ B) :
    covariance g u i j ≤ B ^ 2 := by
  let H := double g u hu
  have hb (a b : Bool) : response H 1 (a,i) (b,j) ≤ B := by
    refine le_trans ?_ (hB a b)
    rw [response_one,response_one,XY.fourier_eq,XY.fourier_eq]
    exact XY.comparison _ H.nonneg (double_mono g hu hz) _ _ _
  have h := cosine_bound H (true,i) (false,i) (true,j) (false,j)
    (hb true true) (hb true false) (hb false true) (hb false false)
  rw [response_one,response_one] at h
  exact h

theorem link_increment {u v z : I → ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hz : u + v ≤ z)
    (i : I) (B : I → ℝ) (hB : ∀ j, v j ≠ 0 → ∀ a b : Bool,
      response (double g z ((add_nonneg hu hv).trans hz)) 1 (a,i) (b,j) ≤ B j) :
    link g (u + v) i - link g u i ≤ ∑ j, 2 * v j * B j ^ 2 := by
  have h (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      (∑ j, 2 * v j * covariance g (u + t • v) i j) ≤ ∑ j, 2 * v j * B j ^ 2 := by
    have h₀ : 0 ≤ u + t • v := add_nonneg hu (smul_nonneg ht.1 hv)
    have h₁ : u + t • v ≤ z := (add_le_add le_rfl (show t • v ≤ v from
      fun j => mul_le_of_le_one_left (hv j) ht.2)).trans hz
    refine Finset.sum_le_sum fun j _ => ?_
    rcases eq_or_ne (v j) 0 with hj|hj
    · simp [hj]
    exact mul_le_mul_of_nonneg_left (covariance_le g h₀ h₁ i j (hB j hj))
      (mul_nonneg zero_le_two (hv j))
  simpa only [one_smul,zero_smul,add_zero] using increment (link_deriv g u v i) h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Ratio
