module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.History.Moment.Choose
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.History.Moment.Variable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.History.Moment.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Reading
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A record uniform over the support radius. The mesh and the inner
observable may both vary. Only their common envelope enters the estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.History.Moment

open Critical MeasureTheory Filter
open NonGaussian (betaChi)
open Stress.Fixed
open Stress.Fixed.Construction
open Displacement.Posterior
open StatisticalMechanics (integral_updateLaw resample continuous_resample)

variable {ν : State} {ρ K R A : ℝ}

private theorem scaled_prediction (X : Bond.Observable) (r : ℕ)
    (ρ : ℝ) (hr : 0 < r) (hA : 0 < A) (Λ : Finset Site) (σ : SpinConfiguration 2) :
    resample betaChi Λ X σ =
      (A / (r:ℝ)^ρ) * gibbsAverage Λ (scaleX X ρ A r) σ := by
  have hn : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hp := Real.rpow_pos_of_pos hn ρ
  simp only [gibbsAverage,scaleX,Pi.smul_apply,smul_eq_mul,integral_const_mul,integral_updateLaw]
  field_simp

theorem local_sixth (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 < ρ)
    (hu : ρ < 3) (hK : 0 < K) :
    ∃ b L : ℕ, 1 ≤ b ∧ 0 < L ∧ ∃ C > (0:ℝ),
      ∀ r n : ℕ, b ≤ r → L*r ≤ n → ∀ X : Bond.Observable,
      DependsOn X (box r : Set Site) → (∀ σ, |X σ| ≤ K) →
      ∀ A : ℝ, K * (r:ℝ)^ρ ≤ A →
      (∀ t : ℝ, r ≤ t → t ≤ (n:ℝ)/4 → t^ρ * DX ν X t ≤ A) →
      (∫ σ, |resample betaChi (ball ((n:ℝ)/16)) X σ|^6 ∂ν.toMeasure) ≤
        C * (A * (4/(n:ℝ))^ρ)^6 := by
  obtain ⟨b,U,V,hcost⟩ := Displacement.Posterior.costs Current.bounded_twist
  obtain ⟨B,hB,G,hG,hg⟩ := source_scaleX hν hρ
  obtain ⟨L,hL,F,hF,hw⟩ := wall_moment_uniform hcost hρ hu
    (show 0 < G+1 by positivity)
  have hU := hcost.pos
  refine ⟨max b B,4*(L+1),by omega,by positivity,U*F*((2:ℝ)^ρ)^6,by positivity,?_⟩
  intro r n hr hn X hX hx A ha hd
  have hr₀ : 0 < r := by omega
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr₀
  have hA : 0 < A := (mul_pos hK (Real.rpow_pos_of_pos hr' ρ)).trans_le ha
  let N := n/4
  have hN : L*r ≤ N := by
    refine (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr ?_
    nlinarith only [hn,Nat.zero_le r]
  have hN' : 0 < N := (Nat.mul_pos hL hr₀).trans_le hN
  have h₁ : 4*(N:ℝ) ≤ n := by exact_mod_cast (show 4*N ≤ n by unfold N; omega)
  have h₂ : (n:ℝ) ≤ 8*N := by exact_mod_cast (show n ≤ 8*N by unfold N; omega)
  have hsrc := hg r ((le_max_right ..).trans hr) X hX K A ((n:ℝ)/4) hK hx ha hd
  let Y := scaleX X ρ A r
  have hy : Local r Y := local_scaleX hX ρ A
  obtain ⟨m,hm,hm',hw'⟩ := hw r N ((le_max_left ..).trans hr) hN Y hy
    (fun σ => (bound_scaleX hA ha hx σ).trans (le_add_of_nonneg_left hG.le))
    (fun s hs hs' => (hsrc s hs (by linarith only [h₁,show (s:ℝ) ≤ N from Nat.cast_le.mpr hs'])).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)))
  have hm₁ : 64*(m:ℝ) ≤ N := by exact_mod_cast hm'
  have hnp : 0 < (N:ℝ) := Nat.cast_pos.mpr hN'
  have h₃ := transfer hν hcost ((le_max_left ..).trans (hr.trans hm))
    (show 2*(m:ℝ) < n/16 by linarith only [h₁,hm₁,hnp]) (hy.mono hm)
  have h₄ := h₃.trans (mul_le_mul_of_nonneg_left hw' hU.le)
  have he (σ) : |resample betaChi (ball ((n:ℝ)/16)) X σ|^6 =
      (A / (r:ℝ)^ρ)^6 * |gibbsAverage (ball ((n:ℝ)/16)) Y σ|^6 := by
    rw [scaled_prediction X r ρ hr₀ hA,abs_mul,abs_of_pos (by positivity),mul_pow]
  simp_rw [he]
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left h₄ (by positivity)).trans ?_
  have hn₀ : 0 < (n:ℝ) := by linarith only [h₁,hnp]
  have hq : (1:ℝ)/N ≤ 2 * (4/(n:ℝ)) := by
    rw [← mul_div_assoc,div_le_div_iff₀ hnp hn₀]
    linarith only [h₂]
  have ht := Real.rpow_le_rpow (by positivity) hq hρ.le
  rw [Real.mul_rpow (by norm_num) (by positivity),Real.div_rpow zero_le_one hnp.le,
    Real.one_rpow,one_div] at ht
  rw [Real.div_rpow hr'.le hnp.le]
  calc
    _ = U*F*(A*((N:ℝ)^ρ)⁻¹)^6 := by field_simp
    _ ≤ U*F*(A*((2:ℝ)^ρ*(4/(n:ℝ))^ρ))^6 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left ht hA.le) 6) (by positivity)
    _ = _ := by ring


theorem local_fourth (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 < ρ)
    (hu : ρ < 3) (hK : 0 < K) :
    ∃ b L : ℕ, 1 ≤ b ∧ 0 < L ∧ ∃ C > (0:ℝ),
      ∀ r n : ℕ, b ≤ r → L*r ≤ n → ∀ X : Bond.Observable,
      DependsOn X (box r : Set Site) → (∀ σ, |X σ| ≤ K) →
      ∀ M : ℝ, 0 < M →
      K * (r:ℝ)^ρ ≤ M * (width 1 n)^ρ * DX ν X (width 1 n) →
      (∀ t : ℝ, r ≤ t → t ≤ width 1 n →
        t^ρ * DX ν X t ≤ M * (width 1 n)^ρ * DX ν X (width 1 n)) →
      (∫ σ, |resample betaChi (ball ((n:ℝ)/16)) X σ /
        (M * DX ν X (width 1 n))|^4 ∂ν.toMeasure) ≤ C := by
  obtain ⟨b,L,hb,hL,C,hC,hh⟩ := local_sixth hν hρ hu hK
  refine ⟨b,L,hb,hL,1+C,by positivity,?_⟩
  intro r n hr hn X hX hx M hM ha hd
  have hr₀ : 0 < r := by omega
  have hn₀ : 0 < (n:ℝ) := Nat.cast_pos.mpr ((Nat.mul_pos hL hr₀).trans_le hn)
  let B := M * DX ν X (width 1 n)
  have hA := (mul_pos hK (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hr₀) ρ)).trans_le ha
  have hR : 0 < width 1 n := by rw [width,one_mul]; positivity
  have hB : 0 < B := by
    have hp : 0 < M * DX ν X (width 1 n) * (width 1 n)^ρ := by
      rwa [mul_right_comm M]
    exact pos_of_mul_pos_left hp (Real.rpow_nonneg hR.le _)
  have hs := hh r n hr hn X hX hx _ ha (by simpa only [width,one_mul] using hd)
  have he : M * width 1 n ^ ρ * DX ν X (width 1 n) * (4/(n:ℝ))^ρ = B := by
    rw [mul_right_comm M,mul_assoc,← Real.mul_rpow hR.le (by positivity),
      show width 1 n * (4/(n:ℝ)) = 1 by unfold width; field_simp,
      Real.one_rpow,mul_one]
  rw [he] at hs
  let Y := fun σ => resample betaChi (ball ((n:ℝ)/16)) X σ / B
  have hl : (∫ σ, |Y σ|^6 ∂ν.toMeasure) ≤ C := by
    simp only [Y,abs_div,abs_of_pos hB,div_pow,integral_div]
    exact (div_le_iff₀ (by positivity)).mpr hs
  have hy : Continuous Y := (continuous_resample _ _ _).div_const _
  have hi (k : ℕ) : Integrable (fun σ => |Y σ|^k) ν.toMeasure :=
    (hy.abs.pow k).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he (σ) : |Y σ|^4 ≤ 1 + |Y σ|^6 := by
    rcases le_total |Y σ| 1 with h' | h'
    · exact (pow_le_one₀ (abs_nonneg _) h').trans (le_add_of_nonneg_right (by positivity))
    · exact (pow_le_pow_right₀ h' (by decide : 4 ≤ 6)).trans (le_add_of_nonneg_left zero_le_one)
  refine (integral_mono (hi 4) ((integrable_const (1:ℝ)).add (hi 6)) he).trans ?_
  rw [integral_add' (integrable_const _) (hi 6),integral_const,probReal_univ,one_smul]
  exact add_le_add_right hl _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.History.Moment
end
