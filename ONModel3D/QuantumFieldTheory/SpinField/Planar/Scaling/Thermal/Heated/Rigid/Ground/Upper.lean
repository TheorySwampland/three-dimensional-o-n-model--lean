module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Ground.Level

/-! A finite-interval version of the high moment transfer. The
constant is independent of the number of intermediate walls. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Ground

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress
open Stress.Fixed hiding gibbsAverage gibbsAverage_finite
open NonGaussian (betaChi)
open Detect (Row gibbsAverage freeCube prediction)
open Truncate (Strong high high_pow high_nonneg)
open Heated.Insertion (Base centered centered_bound centered_depends centered_continuous)
open scoped Topology

variable {ν μ : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {β C A : ℝ} {X : Observable} {r R k : ℕ}


open Stress.Fixed.Shell (mirror)

private theorem scale_step {H F E D M Q x y z s t : ℝ}
    (hH : 0 < H) (hE : 0 < E) (hD : 0 < D) (hM : 0 < M)
    (hF : 0 ≤ F) (hz : 0 ≤ z)
    (hQ : 0 ≤ Q) (he : 2 * H * E * D ≤ 1) (hm : 2 * H * E * M ≤ Q)
    (hr : t ≤ H*s) (hs : 0 ≤ s) (hx : s*x ≤ F) (hy : s*y ≤ Q*F)
    (h : z ≤ E*(M*x+D*y)) : t*z ≤ Q*F := by
  have h₁ := mul_le_mul_of_nonneg_right hm hF
  have h₂ := mul_le_mul_of_nonneg_right he (mul_nonneg hQ hF)
  have h₃ := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ H*E*M)
  have h₄ := mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ H*E*D)
  exact (mul_le_mul hr h hz (by positivity)).trans (by linarith only [h₁,h₂,h₃,h₄])

variable {d : ℝ}

private theorem upper (hd : 0 ≤ d) (hd' : d ≤ 95/32) :
    ∃ b : ℕ, ∃ C > (0:ℝ), ∀ β μ, Row β μ → ∀ r R : ℕ, b ≤ r → 2*r ≤ R →
      ∀ X : Observable, Continuous X → DependsOn X (box r : Set Site) →
      ∀ A ≥ (0:ℝ), (r:ℝ)^d * high β 128 X r ≤ A →
      (∀ s, 2*r ≤ s → s ≤ R → (s:ℝ)^d * prediction β X s ≤ A) →
      (R:ℝ)^d * high β 128 X R ≤ C*A := by
  obtain ⟨b₀,E,hE,h₀⟩ := high_nested
  let η := (2*4^d*E)⁻¹
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨b₁,K,M,hb,hK,hM,hs⟩ := Truncate.estimate hη
  have hK' : (1:ℝ) ≤ K := Nat.one_le_cast.mpr (by omega)
  have hK₀ := zero_lt_one.trans_le hK'
  let H := (4*(K:ℝ))^d
  have hH : 0 < H := by unfold H; positivity
  let Q := max (2*H*E*M) (H*E)
  have hQ : 0 < Q := lt_max_of_lt_left (by positivity)
  have he : 2*H*E*(η*(K:ℝ)^(-(95/32:ℝ))) ≤ 1 := by
    have hx := Real.rpow_le_one_of_one_le_of_nonpos hK' (show d-95/32 ≤ 0 by linarith only [hd'])
    refine le_trans (le_of_eq ?_) hx
    unfold H η
    rw [Real.mul_rpow (by norm_num) hK₀.le,sub_eq_add_neg,Real.rpow_add hK₀]
    field_simp
  refine ⟨max b₀ b₁,Q,hQ,fun β μ hμ r R hr hR X hX hx A hA ha hp => ?_⟩
  have hr₀ := (le_max_left ..).trans hr
  have hr₁ := (le_max_right ..).trans hr
  have hpow {m n : ℕ} (h : m ≤ 4*K*n) : (m:ℝ)^d ≤ H * (n:ℝ)^d := by
    rw [show H = (4*(K:ℝ))^d from rfl,← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) hd
  induction R using Nat.strong_induction_on with
  | ind R ih =>
    by_cases h : R ≤ 4*K*r
    · have hu := h₀ β μ hμ _ _ hr₀ hR _ (by decide : 0 < 128) _ hX hx
      exact (mul_le_mul (hpow h) hu (high_nonneg ..) (by positivity)).trans <|
        le_trans (le_of_eq (by ring)) (mul_le_mul (le_max_right _ _) ha
          (mul_nonneg (by positivity) (high_nonneg ..)) hQ.le)
    let s := R / (2*K)
    have hK₂ : 0 < 2*K := by omega
    have hsr : 2*r ≤ s := (Nat.le_div_iff_mul_le hK₂).mpr
      ((le_of_eq (by ring : 2*r*(2*K) = 4*K*r)).trans (by omega))
    have hsR : 2*(K*s) ≤ R := by rw [← mul_assoc,mul_comm (2*K)]; exact Nat.div_mul_le_self _ _
    have hks : s ≤ K*s := Nat.le_mul_of_pos_left _ (by omega)
    have hs' : s < R := by omega
    have hratio : R ≤ 4*K*s := by
      have hv := Nat.div_add_mod R (2*K)
      change 2*K*s + R%(2*K) = R at hv
      have hu' : R%(2*K) < 2*K := Nat.mod_lt _ hK₂
      have hn' := Nat.le_mul_of_pos_right (2*K) (show 1 ≤ s by omega)
      have hk : 2*K*s + 2*K*s = 4*K*s := by ring
      omega
    have ht₁ := hs β μ hμ s (by omega) _ hX (dependsOn_box_mono (by omega) hx)
    have ht₂ := h₀ β μ hμ (K*s) R (by omega) hsR 128 (by decide) _ hX (dependsOn_box_mono (by omega) hx)
    exact scale_step hH hE (by positivity) hM hA (high_nonneg ..) hQ.le he
      (le_max_left ..) (hpow hratio) (by positivity) (hp s hsr hs'.le)
      (ih s hs' hsr fun j hj hj' => hp j hj (hj'.trans hs'.le))
      (ht₂.trans (mul_le_mul_of_nonneg_left ht₁ hE.le))

theorem high_transfer (hd : 0 ≤ d) (hd' : d ≤ 95/32) :
    ∃ b : ℕ, ∃ C > (0:ℝ), ∀ β μ, Row β μ → ∀ r R : ℕ, 0 < r → b ≤ r → 2*r ≤ R →
      ∀ X : Observable, Continuous X → DependsOn X (box r : Set Site) →
      ∀ A ≥ (0:ℝ), (r:ℝ)^d * high β 128 X r ≤ A →
      (∀ s, 2*r ≤ s → s ≤ R → (s:ℝ)^d * mirror μ X s ≤ A) →
      (R:ℝ)^d * high β 128 X R ≤ C*A := by
  obtain ⟨b,C,hC,h⟩ := upper hd hd'
  obtain ⟨D,hD,ht⟩ := Detect.transfer Current.bounded_twist hd
  let E := max 1 (2*D)
  have hE : 1 ≤ E := le_max_left ..
  refine ⟨b,C*E,mul_pos hC (zero_lt_one.trans_le hE),fun β μ hμ r R hr hb hR X hX hx A hA ha hm => ?_⟩
  rw [mul_assoc]
  refine h β μ hμ r R hb hR X hX hx _ (mul_nonneg (zero_le_one.trans hE) hA)
    (ha.trans (le_mul_of_one_le_left hA hE)) ?_
  intro s hs hs'
  have hh := (mul_le_mul_of_nonneg_left
    (Truncate.prediction_le_high _ _ (by decide : 0 < 128) hX)
    (by positivity : 0 ≤ (r:ℝ)^d)).trans ha
  refine (ht β μ hμ _ _ _ A hr hs hX hx hA (fun t ht ht' => hm t ht (ht'.trans hs'))).trans ?_
  exact (mul_le_mul_of_nonneg_left (add_le_add_left hh A) hD.le).trans
    ((le_of_eq (by ring : D * (A+A) = 2*D*A)).trans (mul_le_mul_of_nonneg_right (le_max_right ..) hA))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Ground
end
