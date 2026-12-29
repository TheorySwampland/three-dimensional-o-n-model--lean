module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Double.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two-sided bounded estimate grows at most polynomially
when the inverted layer has a quadratically shrinking margin. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex

open Critical Stress MeasureTheory
open Equator.Rigid (normalizedLaw)
open Uniqueness.Rank.Radial.Wall.Read (space)
open scoped ENNReal

variable {Q : FieldLaw 2} {Δ : ℝ} (s : Radial.System Q Δ) (h : Joint Q) (z : space Q Δ)

theorem heightConstant_growth (p k : ℕ) (b₀ : Spacing) (hb₀ : b₀.val ≤ 1)
    {κ δ C q : ℝ} (hκ' : κ < 1/2)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/16) (hC : 0 ≤ C) (hq : 1 ≤ q) :
    ∃ B ≥ (0:ℝ), ∀ (n : ℕ) (b : Spacing), b.val = b₀.val/((n:ℝ)+1)^2 →
      heightConstant s h z p b κ δ (C*((n:ℝ)+1)^k) q + 8*‖z‖ ≤ B*((n:ℝ)+1)^(2*k+8) := by
  let F := 2*(C+1)/(b₀.val^2)
  let N := 8 * lpNorm (realize s h z) p (normalizedLaw Q).toMeasure
  let T := 1+(2:ℝ)^(2+2*κ)
  let D := (4/δ)^(-1+κ)*(1-(2:ℝ)^(-1+κ))⁻¹
  let E := (4/δ)^(2+2*κ)
  let J := 1536*((b₀.val/2)^3)⁻¹*‖z‖
  let U := (3072*‖z‖ + 1024*(N*F^2*T)*(δ^3)⁻¹)*D
  let V := (N*F^2)*E
  let W := 8*‖z‖*((δ*b₀.val/4)^3)⁻¹
  have hN : 0 ≤ N := mul_nonneg (by norm_num) lpNorm_nonneg
  have hT : 0 ≤ T := by unfold T; positivity
  have hD : 0 ≤ D := by
    have ha : 0 ≤ 1-(2:ℝ)^(-1+κ) := sub_nonneg.mpr (by
      rw [← Real.rpow_zero (2:ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hκ']))
    unfold D
    positivity
  have hE : 0 ≤ E := by unfold E; positivity
  have hb₀' : 0 < b₀.val := b₀.property
  refine ⟨J+U+V+W+8*‖z‖,by unfold J U V W; positivity,?_⟩
  intro n b hb
  let u := (n:ℝ)+1
  let m := 2*k+8
  have hu : 1 ≤ u := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hup : 0 < u := zero_lt_one.trans_le hu
  have hpow (i : ℕ) : 1 ≤ u^i := one_le_pow₀ hu
  have hb0 : 0 < b.val := b.property
  have hb1 : b.val ≤ 1 := by
    rw [hb]
    exact (div_le_self hb₀'.le (hpow 2)).trans hb₀
  have hC₁ : 0 ≤ C*u^k := mul_nonneg hC (pow_nonneg hup.le _)
  have hCp : (C*u^k)^(1/q) ≤ (C+1)*u^k := by
    have hq0 := zero_lt_one.trans_le hq
    have hx : 1 ≤ (C+1)*u^k := (le_add_of_nonneg_left hC).trans
      (le_mul_of_one_le_right (by positivity) (hpow k))
    refine (Real.rpow_le_rpow hC₁ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (pow_nonneg hup.le _)) (div_nonneg zero_le_one hq0.le)).trans ?_
    exact (Real.rpow_le_rpow_of_exponent_le hx ((div_le_one hq0).mpr hq)).trans_eq (Real.rpow_one _)
  have hbi : (b.val^(1+κ))⁻¹ ≤ (b.val^2)⁻¹ := by
    rw [← Real.rpow_neg hb0.le,← Real.rpow_natCast b.val 2,← Real.rpow_neg hb0.le]
    exact Real.rpow_le_rpow_of_exponent_ge hb0 hb1 (by push_cast; linarith only [hκ'])
  let w := 2*(C*u^k)^(1/q)/b.val^(1+κ)
  have hw : 0 ≤ w := by unfold w; positivity
  have hF : w ≤ F*u^(k+4) := by
    calc
      w = (2*(C*u^k)^(1/q))*(b.val^(1+κ))⁻¹ := div_eq_mul_inv ..
      _ ≤ (2*((C+1)*u^k))*(b.val^2)⁻¹ :=
        mul_le_mul (mul_le_mul_of_nonneg_left hCp zero_le_two) hbi (by positivity) (by positivity)
      _ = _ := by
        rw [hb]
        change (2*((C+1)*u^k))*((b₀.val/u^2)^2)⁻¹ = _
        unfold F
        rw [div_pow,inv_div,pow_add]
        ring
  have hSquare : w^2 ≤ F^2*u^m := by
    refine (pow_le_pow_left₀ hw hF 2).trans_eq ?_
    rw [mul_pow,← pow_mul,show (k+4)*2 = m by unfold m; omega]
  have hInv : ((b.val/2)^3)⁻¹ = ((b₀.val/2)^3)⁻¹*u^6 := by
    rw [hb]
    change (((b₀.val/u^2)/2)^3)⁻¹ = _
    rw [show (b₀.val/u^2)/2 = (b₀.val/2)/u^2 by ring,div_pow,inv_div,← pow_mul]
    ring
  have hLarge : (δ*b.val/4)^(-2-κ) ≤ ((δ*b₀.val/4)^3)⁻¹*u^6 := by
    have hv : 0 < δ*b.val/4 := by positivity
    have hv' : δ*b.val/4 ≤ 1 := by
      have hc' := mul_le_mul_of_nonneg_left hb1 hδ.le
      linarith only [hc',hδ']
    refine (Real.rpow_le_rpow_of_exponent_ge hv hv' (by linarith only [hκ'] :
      -(3:ℝ) ≤ -2-κ)).trans_eq ?_
    rw [Real.rpow_neg hv.le,show (3:ℝ) = (↑(3:ℕ):ℝ) from rfl,Real.rpow_natCast,hb]
    change ((δ*(b₀.val/u^2)/4)^3)⁻¹ = _
    rw [show δ*(b₀.val/u^2)/4 = (δ*b₀.val/4)/u^2 by ring,div_pow,inv_div,← pow_mul]
    ring
  have h6 : u^6 ≤ u^m := pow_le_pow_right₀ hu (by unfold m; omega)
  have hBig : 0 ≤ u^m := pow_nonneg hup.le _
  have hbase : 1536*((b.val/2)^3)⁻¹*‖z‖ ≤ J*u^m := by
    rw [hInv]
    calc
      _ = J*u^6 := by unfold J; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h6 (by unfold J; positivity)
  have hCore : (3072*‖z‖ + 1024*(N*w^2*T)*(δ^3)⁻¹)*D ≤ U*u^m := by
    have hzle := le_mul_of_one_le_right (show 0 ≤ (3072:ℝ)*‖z‖ by positivity) (hpow m)
    have hwle := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSquare hN) hT
    refine (mul_le_mul_of_nonneg_right
      (add_le_add hzle (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwle (by norm_num))
        (inv_nonneg.mpr (pow_nonneg hδ.le _)))) hD).trans_eq ?_
    unfold U
    ring
  have hEnd : (N*w^2)*E ≤ V*u^m := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSquare hN) hE).trans_eq ?_
    unfold V
    ring
  have hOuter : 8*‖z‖*(δ*b.val/4)^(-2-κ) ≤ W*u^m := by
    refine (mul_le_mul_of_nonneg_left hLarge (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left h6 (by positivity)
  unfold heightConstant nearPlaneConstant
  change 1536*((b.val/2)^3)⁻¹*‖z‖ +
    ((3072*‖z‖ + 1024*(N*w^2*T)*(δ^3)⁻¹)*(4/δ)^(-1+κ)*(1-(2:ℝ)^(-1+κ))⁻¹ +
      (N*w^2)*E) + 8*‖z‖*(δ*b.val/4)^(-2-κ) + 8*‖z‖ ≤ _
  rw [mul_assoc (3072*‖z‖ + 1024*(N*w^2*T)*(δ^3)⁻¹)]
  refine (add_le_add (add_le_add (add_le_add hbase (add_le_add hCore hEnd)) hOuter)
    (le_mul_of_one_le_right (by positivity : 0 ≤ 8*‖z‖) (hpow m))).trans_eq ?_
  change _ = (J+U+V+W+8*‖z‖)*u^m
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex
end
