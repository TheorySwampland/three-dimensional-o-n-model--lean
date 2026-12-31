module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Envelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Normalize the posted series by the mass of the central field. The two-sided comparison removes the entire volume factor from the error estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong

open Filter MeasureTheory Real Set Critical NonGaussian
open Equator.Quiet.Profile.Insertion (Frame Rate Pricing PositiveSource Edge)
open Equator.Quiet.Profile.Price (Paid)
open QFTInfra.Foundation (Point)
open Stress.Fixed (Observable)
open Cloud (Route time leg)
open scoped Topology
open Cloud (compactPair)
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (cut_zero cut_one cut_mem)
open scoped Classical

open Expansion (Schedule Series Line adjusted weighted response affine)
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {u : Ultrafilter ℕ}
    {F : ℕ → Frame} {a r x l : ℕ → ℝ} {φ : ℝ → ℝ} {H C : ℝ}

    {f g ω : Point 2 → ℝ} {y : Point 2} {M s d b σ R K J : ℝ}
    {N m : ℕ} {z : ℕ → Site}

variable {G : Frame} {U : ℝ} {S : Schedule G.ν U}
  {D v t V p q w Z L ε : ℝ} {j : Site}

def scaledSeries (G : Frame) (a l : ℝ) (z : Site) (f g : Point 2 → ℝ) (V v t : ℝ) :=
  (G.mass f ^ 2)⁻¹ * adjusted G a l l z f g 0 V v t

theorem priced (h : Line G S p L q w b L L j f g 0)
    (hm : 0 < G.mass f) (hv : v ∈ Icc L b)
    (hk : S.ceiling |V| ≤ K * (G.mass f)^2) :
    Series (K*v^(-(14:ℝ))) (scaledSeries G p L j f g V v) := by
  have hb := h.range.1
  have hx := le_mul_of_one_le_right (abs_nonneg V)
    (one_le_rpow_of_pos_of_le_one_of_nonpos hb.1 hb.2 (by norm_num : -(6:ℝ) ≤ 0))
  refine ((h.adjusted_series hv hx).scale ((G.mass f ^ 2)⁻¹)).mono ?_
  rw [abs_of_pos (by positivity : 0 < (G.mass f ^2)⁻¹),← mul_assoc,← div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (pow_pos hm 2)).mpr hk)
    (rpow_nonneg (h.ready.positive.le.trans hv.1) _)

theorem mass_price {a b u x y : ℝ} (hb : 0 < b) (ha : 0 < a)
    (h₁ : b ≤ D*a) (h₂ : a ≤ D*b) (hd : 1 ≤ D)
    (hx : |u-x*b^2| ≤ ε*a^2) (hy : |x-y| ≤ ε) :
    |(a^2)⁻¹*u| ≤ D^2*(|y| + (D^2+1)*ε) ∧
      |y| ≤ D^2*|(a^2)⁻¹*u| + (D^2+1)*ε := by
  have hε := (abs_nonneg _).trans hy
  have h₃ : (b/a)^2 ≤ D^2 := pow_le_pow_left₀ (by positivity) ((div_le_iff₀ ha).mpr h₁) _
  have h₄ : (a/b)^2 ≤ D^2 := pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hb).mpr h₂) _
  have h₅ : |(a^2)⁻¹*u-x*(b/a)^2| ≤ ε := by
    rw [show (a^2)⁻¹*u-x*(b/a)^2 = (u-x*b^2)/a^2 by field_simp,abs_div,
      abs_of_pos (pow_pos ha 2)]
    exact (div_le_iff₀ (pow_pos ha 2)).mpr hx
  have h₆ := abs_sub_abs_le_abs_sub ((a^2)⁻¹*u) (x*(b/a)^2)
  have h₇ := abs_sub_abs_le_abs_sub (x*(b/a)^2) ((a^2)⁻¹*u)
  rw [abs_sub_comm] at h₇
  rw [abs_mul x,abs_of_nonneg (sq_nonneg (b/a))] at h₆ h₇
  constructor
  · have h₈ := mul_le_mul_of_nonneg_left
      (show |x| ≤ |y| + ε by linarith only [hy,abs_sub_abs_le_abs_sub x y]) (sq_nonneg D)
    have h₉ := one_le_pow₀ hd (n := 4)
    linarith only [h₅,h₆,h₈,mul_le_mul_of_nonneg_left h₃ (abs_nonneg x),
      mul_le_mul_of_nonneg_right h₉ hε]
  have h₈ : |x| ≤ (|(a^2)⁻¹*u|+ε)*D^2 := by
    refine le_trans (le_of_eq ?_) (mul_le_mul
      (show |x| *(b/a)^2 ≤ |(a^2)⁻¹*u|+ε by linarith only [h₅,h₇])
      h₄ (sq_nonneg _) (by positivity))
    field_simp
  rw [abs_sub_comm] at hy
  linarith only [hy,h₈,abs_sub_abs_le_abs_sub y x]

theorem accurate (h : Line G S p L q w b L L j f g 0)
    (hm : 0 < G.mass f) (hv : v ∈ Icc L b) (ht : |t| ≤ 1/2)
    (he : S.error ≤ K*(G.mass f)^2)
    (he' : K*b^(-(10:ℝ))*v^(S.σ/2) ≤ ε)
    (hd : 1 ≤ D) (h₁ : G.mass (affine f g (t/2)) ≤ D*G.mass f)
    (h₂ : G.mass f ≤ D*G.mass (affine f g (t/2)))
    (hz : |response G p L L j f g 0 t - Z| ≤ ε) :
    |scaledSeries G p L j f g V v t| ≤ D^2*(|Z-V| + (D^2+1)*ε) ∧
    |Z-V| ≤ D^2*|scaledSeries G p L j f g V v t| + (D^2+1)*ε := by
  refine mass_price (x := response G p L L j f g 0 t - V) (pos_of_mul_pos_right (hm.trans_le h₂) (zero_le_one.trans hd))
    hm h₁ h₂ hd ?_ ?_
  · refine (h.error hv ht le_rfl V).trans ?_
    have hb := h.range.1.1
    have hp := h.ready.positive.trans_le hv.1
    refine le_trans ?_ (mul_le_mul_of_nonneg_right he' (sq_nonneg (G.mass f)))
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he
      (rpow_nonneg hb.le (-(10:ℝ)))) (rpow_nonneg hp.le (S.σ/2))).trans_eq (by ring)
  rwa [sub_sub_sub_cancel_right]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong
end
