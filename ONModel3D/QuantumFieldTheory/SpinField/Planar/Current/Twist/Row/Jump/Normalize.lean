module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Drop
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Reading

/-! Return to probability weights on the two boxes. The common
normalization cancels from both sides of the prefix comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump

open Scaling.Thermal Scaling.Thermal.Length
open Scaling.Thermal.Length.Weak (level level_pos)
open Scaling.Thermal.Length.Weak.Choose (limit penalty overhead)
open NonGaussian (betaChi)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)

variable {s t n L : ℕ} {β c d ξ H T f Y B R V F P : ℝ}

def premium (L : ℕ) : ℝ := 2 * (16 * 27 * 8^4) * penalty L

theorem premium_pos (L : ℕ) : 0 < premium L := by
  unfold premium penalty
  positivity

theorem amount (ht : 1 ≤ t) (hn : s ≤ n*(16*t)) :
    (s:ℝ)/t * normal s t ≤ (16*27*8^4) * limit s t n := by
  have hp : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have h₀ : (s:ℝ)/t ≤ 16*n := by
    rw [div_le_iff₀ hp,mul_comm (16:ℝ),mul_assoc]
    exact_mod_cast hn
  have h₁ := Linear.volume (by decide : 1 ≤ 3) (le_refl (3*t))
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right
    (mul_le_mul h₀ h₁ (by positivity) (by positivity))
    (show 0 ≤ (2*(s:ℝ))^4 by positivity)).trans_eq ?_)
  · unfold normal
    ring
  unfold limit
  push_cast
  ring

theorem income_ge (hs : 1 ≤ s) (ht : 1 ≤ t) (hn : s ≤ n*(16*t)) (hP : 0 ≤ P)
    (h : P ≤ 2*F) (hb : limit s t n * F ≤ penalty L * B) :
    (s:ℝ)/t * P ≤ premium L * (B / normal s t) := by
  have hl : 0 ≤ limit s t n := by unfold limit; positivity
  rw [← mul_div_assoc,le_div_iff₀ (normal_pos hs t),mul_right_comm]
  refine (mul_le_mul (amount ht hn) h hP (by positivity)).trans ?_
  unfold premium
  linarith only [hb]

def discount (c d ξ H : ℝ) (L : ℕ) :=
  premium L * Real.sqrt (multiplier c d ξ H * factor L * price c (factor L))

theorem discount_pos (hc : 0 < c) (hd : 0 < d) (hξ : 0 < ξ) (hH : 0 < H) (L : ℕ) :
    0 < discount c d ξ H L := by
  have hf := zero_lt_one.trans_le (factor_ge L)
  exact mul_pos (premium_pos _) (Real.sqrt_pos_of_pos (mul_pos
    (mul_pos (multiplier_pos hc hd hξ hH) hf) (price_pos hf)))

theorem normalized (hβ : β ∈ Set.Ioc 0 betaChi) (ht : 1 ≤ t) (hs : t ≤ s)
    (hn : s ≤ n*(16*t)) (hn' : n*(8*t) ≤ s)
    (hc : 0 < c) (hd : 0 < d) (hξ : 0 < ξ) (hH : 0 < H)
    (hT : 0 ≤ T) (hf : 0 ≤ f) (hY : 0 ≤ Y) (hP : 0 ≤ P) (hV : 0 ≤ V)
    (h : P ≤ 2*F) (hb : limit s t n * F ≤ penalty L * B)
    (hr : R ≤ overhead s t n L * Y) (hv : V ≤ toll β c L s t * Y)
    (he : (B*units β s t)^2 ≤ multiplier c d ξ H * (T*f)^2 * R * V) :
    P * level β s^2 ≤ (discount c d ξ H L * ((s:ℝ)/t)^(-(1/6):ℝ) * T) *
      (Y / (box (3*s)).card) * f := by
  let M : ℝ := (box (3*s)).card
  let N : ℝ := (box (3*t)).card
  let J := normal s t
  have hm : 0 < M := by unfold M; rw [box_card]; positivity
  have hN : 0 < N := by unfold N; rw [box_card]; positivity
  have hJ : 0 < J := normal_pos (ht.trans hs) t
  have h₀ : 0 < (s:ℝ)/t := div_pos (Nat.cast_pos.mpr (ht.trans hs)) (Nat.cast_pos.mpr ht)
  have h₁ := zero_lt_one.trans_le (factor_ge L)
  have h₂ := level_pos hβ ht
  unfold discount
  refine drop_raw (b := R/(M*J)) (Z := V/(M*N^2*level β t^2*J)) h₀
    (multiplier_pos hc hd hξ hH).le h₁.le (price_pos h₁).le
    (premium_pos L).le hT hf (div_nonneg hY hm.le) hP (sq_nonneg _)
    (by positivity) ?_ (income_ge (ht.trans hs) ht hn hP h hb) ?_ ?_
  · change (B*(level β s^2*M*N*level β t))^2 ≤ _ at he
    change (B/J * level β s^2)^2 ≤ _
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos (mul_pos (mul_pos (mul_pos hJ hm) hN) h₂))
    exact le_trans (le_of_eq (by field_simp)) (he.trans_eq (by field_simp))
  · rw [div_le_iff₀ (mul_pos hm hJ)]
    refine hr.trans ((mul_le_mul_of_nonneg_right (overhead_le L ht hs hn') hY).trans_eq ?_)
    change _ * J * Y = _ * (Y / M) * (M * J)
    field_simp
  · rw [div_le_iff₀ (by positivity)]
    refine hv.trans_eq ?_
    change J * (_ * N^2 * level β t^2) * Y = _ * (Y/M) * _
    field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump
end
