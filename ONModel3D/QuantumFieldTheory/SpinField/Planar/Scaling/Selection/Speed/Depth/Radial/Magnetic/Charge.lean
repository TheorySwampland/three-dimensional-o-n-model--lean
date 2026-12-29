module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Extension.Supremum
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Mark.Read
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A fixed prefix spends at most half the available width. The
remaining half gives a uniform factorial bound on the suffix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Charge

open Selection.Terminal

private def tick (n : ℕ) : ℝ := 1/(2*((n:ℝ)+1))

private theorem tick_pos (n : ℕ) : 0 < tick n := by unfold tick; positivity

private theorem tick_half (n : ℕ) : (n:ℝ)*tick n ≤ 1/2 := by
  rw [tick,mul_one_div,div_le_iff₀ (by positivity)]
  linarith

variable {ι α Ω : Type} {C : ℝ} {W : ℝ → α → ℝ} {D : α → ι → α}

private theorem prefix_price (hC : 0 < C)
    (hD : ∀ a b, 0 ≤ a → a < b → b ≤ 1 → ∀ x i, W b (D x i) ≤ C/(b-a) * W a x)
    {t : ℝ} (ht : 0 < t) (w : List ι) (x : α) {a : ℝ}
    (ha : 0 ≤ a) (hb : a+(w.length:ℝ)*t ≤ 1) :
    W (a+(w.length:ℝ)*t) (w.foldl D x) ≤ (C/t)^w.length * W a x := by
  induction w generalizing x a with
  | nil => simp
  | cons i w ih =>
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul] at hb ⊢
    rw [show a+((w.length:ℝ)*t+t) = a+t+(w.length:ℝ)*t by ring,
      List.foldl_cons,pow_succ,mul_assoc]
    have h₁ : a+t+(w.length:ℝ)*t ≤ 1 := by linarith only [hb]
    have h₂ : a+t ≤ 1 := (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) ht.le)).trans h₁
    have hu := hD a (a+t) ha (lt_add_of_pos_right _ ht) h₂ x i
    rw [add_sub_cancel_left] at hu
    exact (ih (D x i) (add_nonneg ha ht.le) h₁).trans
      (mul_le_mul_of_nonneg_left hu (pow_nonneg (div_nonneg hC.le ht.le) _))

private theorem suffix_price (hC : 0 < C) (n : ℕ) :
    (C/tick n)^n ≤ (2*C*Real.exp 1)^n * Real.exp 1 * (n.factorial:ℝ) := by
  have h : C/tick n = (2*C)*((n:ℝ)+1) := by
    rw [tick,div_div_eq_mul_div,div_one]
    ring
  calc
    _ = (2*C)^n * ((n:ℝ)+1)^n := by rw [h,mul_pow]
    _ ≤ (2*C)^n * ((Real.exp 1)^(n+1)*(n.factorial:ℝ)) :=
      mul_le_mul_of_nonneg_left (Letter.Period.Mark.factorial n) (by positivity)
    _ = _ := by rw [pow_succ,mul_pow]; ring

/-- Weighted observations with a one-step inverse-width loss satisfy the
factorial growth condition uniformly in their initial labels. -/
theorem bounded (T : Observation ι α) (z : Ω → α) (c : Ω → ℝ)
    (hc : ∀ ω, 0 < c ω) (hb : ∀ ω, c ω * W 0 (z ω) ≤ 1) (hC : 0 < C)
    (hD : ∀ a b, 0 ≤ a → a < b → b ≤ 1 → ∀ x i,
      W b (T.shift x i) ≤ C/(b-a) * W a x)
    (hW : ∀ a, 0 ≤ a → a ≤ 1 → ∀ x, ‖T.seed x‖ ≤ W a x) :
    Extension.Bounded T z c := by
  intro v
  let a := (v.length:ℝ)*tick v.length
  let B := (C/tick v.length)^v.length
  let G := 2*C*Real.exp 1
  let A := max (B*Real.exp 1) G
  have hB : 0 ≤ B := pow_nonneg (div_nonneg hC.le (tick_pos _).le) _
  have hG : 0 < G := mul_pos (mul_pos (by norm_num) hC) (Real.exp_pos _)
  have hA : 0 < A := hG.trans_le (le_max_right _ _)
  refine ⟨A,hA,fun w ω => ?_⟩
  have ha : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) (tick_pos _).le
  have ha' : a ≤ 1/2 := tick_half _
  have hab : a+(w.length:ℝ)*tick w.length ≤ 1 := by linarith only [ha',tick_half w.length]
  have hprefix : W a (v.foldl T.shift (z ω)) ≤ B * W 0 (z ω) := by
    have h : (0:ℝ)+(v.length:ℝ)*tick v.length ≤ 1 := by
      rw [zero_add]
      exact ha'.trans (by norm_num)
    simpa only [zero_add] using prefix_price hC hD (tick_pos _) v (z ω) le_rfl h
  have hweighted : c ω * W a (v.foldl T.shift (z ω)) ≤ B := calc
    _ ≤ c ω * (B * W 0 (z ω)) := mul_le_mul_of_nonneg_left hprefix (hc ω).le
    _ = B * (c ω * W 0 (z ω)) := mul_left_comm _ _ _
    _ ≤ B := (mul_le_mul_of_nonneg_left (hb ω) hB).trans_eq (mul_one _)
  have hseed : ∀ a, 0 ≤ a → a ≤ 1 → ∀ x, ‖(‖T.seed x‖:ℝ)‖ ≤ W a x := by
    intro a h₀ h₁ x
    simpa only [Real.norm_of_nonneg (norm_nonneg (T.seed x))] using hW a h₀ h₁ x
  have hs := Letter.Period.Mark.price T.shift (fun x : α => ‖T.seed x‖)
    hC hD hseed (tick_pos _) w (v.foldl T.shift (z ω)) ha hab
  rw [Real.norm_of_nonneg (norm_nonneg _)] at hs
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hc ω).le,Extension.move,List.foldl_append]
  calc
    _ ≤ c ω * ((C/tick w.length)^w.length * W a (v.foldl T.shift (z ω))) :=
      mul_le_mul_of_nonneg_left hs (hc ω).le
    _ = (C/tick w.length)^w.length * (c ω * W a (v.foldl T.shift (z ω))) := mul_left_comm _ _ _
    _ ≤ (C/tick w.length)^w.length * B :=
      mul_le_mul_of_nonneg_left hweighted (pow_nonneg (div_nonneg hC.le (tick_pos _).le) _)
    _ ≤ (G^w.length * Real.exp 1 * (w.length.factorial:ℝ))*B :=
      mul_le_mul_of_nonneg_right (suffix_price hC _) hB
    _ = (G^w.length * (B*Real.exp 1)) * (w.length.factorial:ℝ) := by ring
    _ ≤ A^(w.length+1) * (w.length.factorial:ℝ) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (pow_le_pow_left₀ hG.le (le_max_right _ _) _) (le_max_left _ _)
          (mul_nonneg hB (Real.exp_pos _).le) (pow_nonneg hA.le _)) (Nat.cast_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Charge
end
