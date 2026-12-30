module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One washing step in numbers. The correlation gain beyond the area
power pays for the area of the outer ring, for its thickness, for the
threshold and for every polynomial in the logarithm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain

open Real

/-- Any positive power of the scale absorbs polynomials in its logarithm. -/
theorem absorb_log (C : ℝ) (J : ℕ) {e : ℝ} (he : 0 < e) :
    ∃ δ > (0:ℝ), δ ≤ 1 ∧ ∀ d : ℝ, 0 < d → d ≤ δ → C * (1 - log d)^J * d^e ≤ 1 := by
  let a := e/(2*((J:ℝ)+1))
  have ha : 0 < a := by positivity
  let K := |C| * (1+1/a)^J + 1
  have hK : 1 ≤ K := le_add_of_nonneg_left (by positivity)
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  let δ := K^(-(2/e))
  have hδ : 0 < δ := rpow_pos_of_pos hK₀ _
  have hδ₁ : δ ≤ 1 := rpow_le_one_of_one_le_of_nonpos hK (by
    have : 0 < 2/e := by positivity
    linarith only [this])
  refine ⟨δ,hδ,hδ₁,fun d hd hdδ => ?_⟩
  have hd₁ : d ≤ 1 := hdδ.trans hδ₁
  have hlog : 1 - log d ≤ (1+1/a) * d^(-a) := by
    have h₁ := log_le_rpow_div (inv_nonneg.mpr hd.le) ha
    rw [log_inv,inv_rpow hd.le,← rpow_neg hd.le] at h₁
    have h₂ : 1 ≤ d^(-a) := one_le_rpow_of_pos_of_le_one_of_nonpos hd hd₁ (by linarith only [ha])
    have h₃ : d^(-a)/a = (1/a)*d^(-a) := by ring
    rw [h₃] at h₁
    linarith only [h₁,h₂]
  have hl : 0 ≤ 1 - log d := by linarith only [log_nonpos hd.le hd₁]
  have hp := pow_le_pow_left₀ hl hlog J
  rw [mul_pow,← rpow_natCast (d^(-a)),← rpow_mul hd.le] at hp
  have h₄ : d^(-a*(J:ℝ)) * d^e ≤ d^(e/2) := by
    rw [← rpow_add hd]
    refine rpow_le_rpow_of_exponent_ge hd hd₁ ?_
    have : a*(J:ℝ) ≤ e/2 := by
      unfold a
      rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [he,Nat.cast_nonneg (α := ℝ) J]
    linarith only [this]
  have h₅ : d^(e/2) ≤ K⁻¹ := by
    refine (rpow_le_rpow hd.le hdδ (by positivity)).trans_eq ?_
    unfold δ
    rw [← rpow_mul hK₀.le,show -(2/e)*(e/2) = -1 by field_simp,rpow_neg_one]
  calc
    _ ≤ |C| * (1 - log d)^J * d^e := by
      gcongr
      exact le_abs_self C
    _ ≤ |C| * ((1+1/a)^J * d^(-a*(J:ℝ))) * d^e := by gcongr
    _ = |C| * (1+1/a)^J * (d^(-a*(J:ℝ)) * d^e) := by ring
    _ ≤ K * K⁻¹ := mul_le_mul (le_add_of_nonneg_right zero_le_one) (h₄.trans h₅)
      (by positivity) hK₀.le
    _ = 1 := mul_inv_cancel₀ hK₀.ne'

private theorem hoelder {d o α b : ℝ} {M : ℕ} (hd : 0 < d) (hd₁ : d ≤ 1) (ho : 0 ≤ o)
    (hα : 0 < α) (hα₁ : α ≤ 1) (hM : 4*(M:ℝ)*α ≤ b) :
    o^(1-α) ≤ d^(-b) * o + d^(4*(M:ℝ)-b) := by
  have hq : (d^(4*(M:ℝ)))^(-α) ≤ d^(-b) := by
    rw [← rpow_mul hd.le]
    exact rpow_le_rpow_of_exponent_ge hd hd₁ (by linarith only [hM])
  rcases le_or_gt (d^(4*(M:ℝ))) o with h | h
  · have ho₀ : 0 < o := (rpow_pos_of_pos hd _).trans_le h
    have h₁ : o^(-α) ≤ d^(-b) :=
      (rpow_le_rpow_of_nonpos (rpow_pos_of_pos hd _) h (by linarith only [hα])).trans hq
    refine le_trans ?_ (le_add_of_nonneg_right (rpow_nonneg hd.le _))
    rw [sub_eq_add_neg,rpow_add ho₀,rpow_one,mul_comm]
    exact mul_le_mul_of_nonneg_right h₁ ho
  refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg (rpow_nonneg hd.le _) ho))
  refine (rpow_le_rpow ho h.le (by linarith only [hα₁])).trans ?_
  rw [← rpow_mul hd.le]
  exact rpow_le_rpow_of_exponent_ge hd hd₁ (by linarith only [hM])

/-- The two signs of the inner contrast have first law `a i`, their
rings have mass `o i` and their intersections mass `x i`. -/
theorem wash_step {β y v b α C : ℝ} {J M : ℕ} (hy : 0 ≤ y) (hb : b = (β-2)*y) (hb₀ : 0 < b)
    (hb₁ : b ≤ 1) (hv : v ≤ b/20) (hC : 1 ≤ C) (hM : 1 ≤ M)
    (hα : 0 < α) (hα₁ : α ≤ 1) (hαM : 4*(M:ℝ)*α ≤ b/20) :
    ∃ δ > (0:ℝ), ∀ d : ℝ, 0 < d → d ≤ δ → ∀ τ ε : ℝ, 0 ≤ τ → 0 ≤ ε →
      τ + 2*ε ≤ b/100 → ∀ u : ℝ, 0 ≤ u → u ≤ C*(1 - log d)^J →
      ∀ (B W n E : ℝ) (a o x : Fin 2 → ℝ), 0 ≤ B → 0 ≤ W → (∀ i, 0 ≤ o i) →
      B ≤ d^(-τ) * (x 0 + x 1 + E) → E ≤ C * d^(5*(M:ℝ)) →
      (∀ i, x i ≤ 2*a i*o i + C*u*d^(β*y)*(o i)^(1-α)) →
      (∀ i, a i ≤ 2*B) → (∀ i, o i ≤ 2*n) → (∀ i, o i ≤ d^(1/2:ℝ)) →
      n ≤ C*d^(-(2*y+v+2*(τ+ε)+2*ε))*W + d^(4*(M:ℝ)) →
      B ≤ d^(b/4)*W + d^(3*(M:ℝ)) := by
  obtain ⟨δ₁,hδ₁,hδ₁',h₁⟩ := absorb_log (16*C^3) J (show 0 < b/4 by positivity)
  obtain ⟨δ₂,hδ₂,hδ₂',h₂⟩ := absorb_log (32*C^2) J (show (0:ℝ) < 1 by norm_num)
  obtain ⟨δ₃,hδ₃,hδ₃',h₃⟩ := absorb_log (16*C) 0 (show (0:ℝ) < 1/4 by norm_num)
  refine ⟨min δ₁ (min δ₂ δ₃),by positivity,?_⟩
  intro d hd hdδ τ ε hτ hε hτε u hu huC B W n E a o x hB hW ho hBx hE hx ha hon hos hn
  have hd₁ : d ≤ 1 := (hdδ.trans (min_le_left _ _)).trans hδ₁'
  have e₁ := h₁ d hd (hdδ.trans (min_le_left _ _))
  have e₂ := h₂ d hd ((hdδ.trans (min_le_right _ _)).trans (min_le_left _ _))
  have e₃ := h₃ d hd ((hdδ.trans (min_le_right _ _)).trans (min_le_right _ _))
  rw [pow_zero,mul_one] at e₃
  rw [rpow_one] at e₂
  have hl : 0 ≤ 1 - log d := by linarith only [log_nonpos hd.le hd₁]
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  have hexp {s t : ℝ} (h : t ≤ s) : d^s ≤ d^t := rpow_le_rpow_of_exponent_ge hd hd₁ h
  have hpos (s : ℝ) : 0 < d^s := rpow_pos_of_pos hd s
  have hβ : β*y = b + 2*y := by rw [hb]; ring
  -- the product term is absorbed
  have hprod (i : Fin 2) : d^(-τ) * (2*a i*o i) ≤ B/4 := by
    have h₄ : 2*a i*o i ≤ 4*B*d^(1/2:ℝ) :=
      mul_le_mul (by linarith only [ha i]) (hos i) (ho i) (by positivity)
    have h₅ : d^(-τ)*d^(1/2:ℝ) ≤ d^(1/4:ℝ) := by
      rw [← rpow_add hd]
      exact hexp (by linarith only [hτε,hε,hb₁])
    have h₆ : d^(1/4:ℝ) ≤ 1/16 := by
      have : 16*d^(1/4:ℝ) ≤ 16*C*d^(1/4:ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (hpos _).le
        linarith only [hC]
      linarith only [this,e₃]
    calc
      _ ≤ d^(-τ)*(4*B*d^(1/2:ℝ)) := mul_le_mul_of_nonneg_left h₄ (hpos _).le
      _ = 4*B*(d^(-τ)*d^(1/2:ℝ)) := by ring
      _ ≤ 4*B*(1/16) := mul_le_mul_of_nonneg_left (h₅.trans h₆) (by positivity)
      _ = _ := by ring
  -- one ring term
  let q := d^(4*(M:ℝ))
  have hring (i : Fin 2) : d^(-τ)*(C*u*d^(β*y)*(o i)^(1-α)) ≤
      4*C^2*u*d^(b/2)*W + 3*C*u*d^(4*(M:ℝ)) := by
    have h₄ := hoelder (M := M) hd hd₁ (ho i) hα hα₁ hαM
    have h₅ : (o i)^(1-α) ≤ d^(-(b/20))*(2*(C*d^(-(2*y+v+2*(τ+ε)+2*ε))*W + q)) + d^(4*(M:ℝ)-b/20) := by
      refine h₄.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (hpos _).le) le_rfl)
      exact (hon i).trans (mul_le_mul_of_nonneg_left hn zero_le_two)
    have h₆ : d^(-τ)*d^(β*y)*(d^(-(b/20))*d^(-(2*y+v+2*(τ+ε)+2*ε))) ≤ d^(b/2) := by
      rw [← rpow_add hd,← rpow_add hd,← rpow_add hd,hβ]
      exact hexp (by linarith only [hv,hτε,hε,hτ,hb₀])
    have h₇ : d^(-τ)*d^(β*y)*d^(-(b/20)) ≤ 1 := by
      rw [← rpow_add hd,← rpow_add hd,hβ]
      exact rpow_le_one hd.le hd₁ (by linarith only [hτε,hε,hb₀,hy])
    have h₈ : d^(4*(M:ℝ)-b/20) = q*d^(-(b/20)) := by
      unfold q
      rw [← rpow_add hd]
      congr 1
    calc
      _ ≤ d^(-τ)*(C*u*d^(β*y)*(d^(-(b/20))*(2*(C*d^(-(2*y+v+2*(τ+ε)+2*ε))*W + q)) +
          d^(4*(M:ℝ)-b/20))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₅ ?_) (hpos _).le
        have := hpos (β*y)
        positivity
      _ = 2*C^2*u*W*(d^(-τ)*d^(β*y)*(d^(-(b/20))*d^(-(2*y+v+2*(τ+ε)+2*ε)))) +
          3*C*u*q*(d^(-τ)*d^(β*y)*d^(-(b/20))) := by rw [h₈]; ring
      _ ≤ 2*C^2*u*W*d^(b/2) + 3*C*u*q*1 := by
        have hq : 0 < q := hpos _
        gcongr
      _ ≤ _ := by
        have h₉ : 0 ≤ C^2*u*W*d^(b/2) := by
          have := hpos (b/2)
          positivity
        change _ ≤ 4*C^2*u*d^(b/2)*W + 3*C*u*q
        linarith only [h₉]
  have hEτ : d^(-τ)*E ≤ C*d^(4*(M:ℝ)) := by
    have hm : (1:ℝ) ≤ M := by exact_mod_cast hM
    calc
      _ ≤ d^(-τ)*(C*d^(5*(M:ℝ))) := mul_le_mul_of_nonneg_left hE (hpos _).le
      _ = C*(d^(-τ)*d^(5*(M:ℝ))) := by ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ hC₀.le
        rw [← rpow_add hd]
        exact hexp (by linarith only [hm,hτε,hε,hb₁])
  have htotal : B ≤ B/2 + (8*C^2*u*d^(b/2)*W + 6*C*u*d^(4*(M:ℝ))) + C*d^(4*(M:ℝ)) := by
    have h₄ (i : Fin 2) : d^(-τ)*x i ≤ B/4 + (4*C^2*u*d^(b/2)*W + 3*C*u*d^(4*(M:ℝ))) := by
      refine (mul_le_mul_of_nonneg_left (hx i) (hpos _).le).trans ?_
      rw [mul_add]
      exact add_le_add (hprod i) (hring i)
    have h₅ : d^(-τ)*(x 0 + x 1 + E) = d^(-τ)*x 0 + d^(-τ)*x 1 + d^(-τ)*E := by ring
    rw [h₅] at hBx
    linarith only [hBx,h₄ 0,h₄ 1,hEτ]
  have hmain : 16*C^2*u*d^(b/2)*W ≤ d^(b/4)*W := by
    refine mul_le_mul_of_nonneg_right ?_ hW
    have h₄ : d^(b/2) = d^(b/4)*d^(b/4) := by rw [← rpow_add hd]; congr 1; ring
    rw [h₄]
    calc
      _ = 16*C^2*u*d^(b/4)*d^(b/4) := by ring
      _ ≤ 16*C^2*(C*(1 - log d)^J)*d^(b/4)*d^(b/4) := by
        have := hpos (b/4)
        gcongr
      _ = 16*C^3*(1 - log d)^J*d^(b/4)*d^(b/4) := by ring
      _ ≤ 1*d^(b/4) := mul_le_mul_of_nonneg_right e₁ (hpos _).le
      _ = _ := one_mul _
  have hrest : 12*C*u*d^(4*(M:ℝ)) + 2*C*d^(4*(M:ℝ)) ≤ d^(3*(M:ℝ)) := by
    have hm : (1:ℝ) ≤ M := by exact_mod_cast hM
    have h₄ : d^(4*(M:ℝ)) ≤ d*d^(3*(M:ℝ)) := by
      nth_rewrite 2 [← rpow_one d]
      rw [← rpow_add hd]
      exact hexp (by linarith only [hm])
    have h₅ : 12*C*u*d ≤ 1/2 := by
      have h₆ : 12*C*u*d ≤ 12*C*(C*(1 - log d)^J)*d := by gcongr
      have h₇ : 32*C^2*(1 - log d)^J*d ≤ 1 := e₂
      have h₈ : 0 ≤ C^2*(1 - log d)^J*d := by positivity
      linarith only [h₆,h₇,h₈]
    have h₆ : 2*C*d ≤ 1/2 := by
      have h₇ : d ≤ d^(1/4:ℝ) := by
        nth_rewrite 1 [← rpow_one d]
        exact hexp (by norm_num)
      have h₈ := mul_le_mul_of_nonneg_left h₇ hC₀.le
      linarith only [h₈,e₃]
    calc
      _ = (12*C*u+2*C)*d^(4*(M:ℝ)) := by ring
      _ ≤ (12*C*u+2*C)*(d*d^(3*(M:ℝ))) := mul_le_mul_of_nonneg_left h₄ (by positivity)
      _ = (12*C*u*d+2*C*d)*d^(3*(M:ℝ)) := by ring
      _ ≤ 1*d^(3*(M:ℝ)) := mul_le_mul_of_nonneg_right (by linarith only [h₅,h₆]) (hpos _).le
      _ = _ := one_mul _
  linarith only [htotal,hmain,hrest]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain
end
