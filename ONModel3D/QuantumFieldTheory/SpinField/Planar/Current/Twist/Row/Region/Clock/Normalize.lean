module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Normalize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Definition

/-! Recover the price from the ordinary time and the retained field
mass. The exponent comes from half the difference between linear
growth and the stopped volume estimate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Clock

open Current.Field.Time
open Scaling.Thermal.Length.Weak.Choose (limit overhead penalty)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open Jump (normal normal_pos factor_ge premium premium_pos)
variable {K H C D A T f X P u B b Z F Y V R : ℝ} {s t n L : ℕ}

theorem drop_time (hK : 0 < K) (hH : 0 ≤ H) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hA : 0 ≤ A) (hT : 0 ≤ T) (hf : 0 ≤ f) (hX : 0 ≤ X) (hP : 0 ≤ P) (hu : 0 ≤ u)
    (hZ : 0 ≤ Z) (h : (B * u)^2 ≤ H * (T*f)^2 * b * Z)
    (h₀ : K * P ≤ A * B) (h₁ : b ≤ C*K*X) (h₂ : Z ≤ D*K^Volume.power*X) :
    P*u ≤ (A * Real.sqrt (H*C*D) * K^(-(9/140):ℝ) * T) * X * f := by
  have hv : Z ≤ (D * K^(Volume.power-2/3)) * K^(2/3:ℝ) * X := by
    rw [mul_assoc D,← Real.rpow_add hK,sub_add_cancel]
    exact h₂
  refine (Jump.drop_raw hK hH hC (by positivity) hA hT hf hX hP hu hZ h h₀ h₁ hv).trans_eq ?_
  rw [← mul_assoc (H*C),Real.sqrt_mul' _ (by positivity : 0 ≤ K^(Volume.power-2/3)),
    Real.sqrt_eq_rpow (K^(Volume.power-2/3)),← Real.rpow_mul hK.le,
    mul_assoc A, mul_assoc (Real.sqrt _),← Real.rpow_add hK]
  norm_num [Volume.power,mul_assoc]

theorem normalized (ht : 1 ≤ t) (hs : t ≤ s) (hn : s ≤ n*(16*t)) (hn' : n*(8*t) ≤ s)
    (hH : 0 ≤ H) (hC : 0 ≤ C) (hT : 0 ≤ T) (hf : 0 ≤ f) (hY : 0 ≤ Y) (hu : 0 ≤ u)
    (hP : 0 ≤ P) (hV : 0 ≤ V) (h : P ≤ 2*F) (hb : limit s t n * F ≤ penalty L * B)
    (hr : R ≤ overhead s t n L * Y)
    (hv : V ≤ C * ((s:ℝ)/t)^Volume.power * normal s t * Volume.unit t * Y)
    (he : (B * (u * (box (3*s)).card))^2 ≤ H * (T*f)^2 / Volume.unit t * R * V) :
    P*u ≤ (premium L * Real.sqrt (H * Jump.factor L * C) * ((s:ℝ)/t)^(-(9/140):ℝ) * T) *
      (Y / (box (3*s)).card) * f := by
  let M : ℝ := (box (3*s)).card
  let J := normal s t
  have hm : 0 < M := by unfold M; rw [box_card]; positivity
  have hJ : 0 < J := normal_pos (ht.trans hs) t
  have h₀ : 0 < (s:ℝ)/t := div_pos (Nat.cast_pos.mpr (ht.trans hs)) (Nat.cast_pos.mpr ht)
  have hU := Volume.unit_pos ht
  refine drop_time (b := R/(M*J)) (Z := V/(M*J*Volume.unit t)) h₀ hH
    (zero_le_one.trans (factor_ge L)) hC (premium_pos L).le hT hf (div_nonneg hY hm.le)
    hP hu (by positivity) ?_ (Jump.income_ge (ht.trans hs) ht hn hP h hb) ?_ ?_
  · change (B*(u*M))^2 ≤ _ at he
    change (B/J * u)^2 ≤ _
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos (mul_pos hJ hm))
    exact le_trans (le_of_eq (by field_simp)) (he.trans_eq (by field_simp))
  · rw [div_le_iff₀ (mul_pos hm hJ)]
    refine hr.trans ((mul_le_mul_of_nonneg_right (Jump.overhead_le L ht hs hn') hY).trans_eq ?_)
    change _ * J * Y = _ * (Y / M) * (M * J)
    field_simp
  · rw [div_le_iff₀ (by positivity)]
    refine hv.trans_eq ?_
    change _ * J * _ * Y = _ * (Y/M) * _
    field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Clock
