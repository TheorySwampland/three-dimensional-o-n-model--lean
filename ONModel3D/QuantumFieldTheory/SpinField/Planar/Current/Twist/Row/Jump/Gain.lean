module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Source.Field

/-! The gain at the selected window, with the actual mass that
reaches the small target before visiting the field vertex. The
denominator from the ordinary leg stays on the opposite side of
the inequality, so the zero-mass case is included. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump

open StatisticalMechanics.PhaseDiagram Decay.Radial
open Scaling.Thermal Scaling.Thermal.Length
open Scaling.Thermal.Length.Weak (level level_pos)
open Scaling.Thermal.Length.Weak.Lower (bad)
open NonGaussian (betaChi)
open NonGaussian.Bridge (response response_nonneg)

def multiplier (c d ξ H : ℝ) : ℝ :=
  (2 * (2/ξ) * (72 * Critical.slidingConstant) * H) / (d * (c/1372))^2

theorem multiplier_pos {c d ξ H : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hξ : 0 < ξ) (hH : 0 < H) : 0 < multiplier c d ξ H := by
  have hs := Critical.slidingConstant_pos
  unfold multiplier
  positivity

private theorem gain_price {a b B c d u v A ξ H L : ℝ}
    (hc : 0 < c) (hd : 0 < d) (hv : 0 < v)
    (hB : 0 ≤ B) (ha : B * v ≤ A * a)
    (hl : (d * a * (c/1372 * u))^2 ≤
      b * (2 * (2/ξ) * (72 * Critical.slidingConstant * v) * H * L)) :
    (B * u)^2 ≤ multiplier c d ξ H * A^2 * b * (L / v) := by
  have hp : 0 < (d*(c/1372))^2 * v^2 := by positivity
  have he := pow_le_pow_left₀ (mul_nonneg hB hv.le) ha 2
  have hn := mul_le_mul_of_nonneg_right he (sq_nonneg (d*(c/1372)*u))
  have hr := mul_le_mul_of_nonneg_left hl (sq_nonneg A)
  apply le_of_mul_le_mul_right _ hp
  refine le_trans ?_ (hr.trans_eq ?_)
  · linarith only [hn]
  unfold multiplier
  field_simp

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (G : NonGaussian.Bridge.Graph I E) (q : I → ℝ) (P : Site → I)
    {β c d ξ H : ℝ} {s t L : ℕ} {z : Site} {D : Finset Site} {y : I}

def chargeLoss (β : ℝ) (s t : ℕ) (D : Finset Site) (y : I) : ℝ :=
  meanLoss G q D P P (box (3*s)) y / level β t^2

structure Good (β c d ξ H : ℝ) (z : Site) (D : Finset Site) (s L t : ℕ) (y : I) : Prop where
  bound : 2 * ((bad G q P D s (c * X β s)).card:ℝ) * (s:ℝ)^2 ≤ D.card * (t:ℝ)^2
  upper : ∀ i ∈ D, ∀ v ∈ box (3*s),
    response G q (P i) (P v) ≤ 2 * spinTwoPoint (XY.freeState β) (v-i)
  lower : ∀ i ∈ D, d * mean G q P D y ≤ response G q y (P i)
  loss : TwoLabel G q P y D β ξ H z s L t

theorem gain_hit (hβ : β ∈ Set.Ioc 0 betaChi) (hq : 0 ≤ q)
    (ht : 1 ≤ t) (hs : t ≤ s) (hD : (t:ℝ)^3 ≤ D.card) (hL : 6 ≤ L)
    (hc : 0 < c) (hd : 0 < d) (hH : 0 ≤ H)
    (hz : z ∈ box (2*s)) (hi : ∀ i ∈ D, i-z ∈ box (3*t)) (hF : D ⊆ box (3*s))
    (hξ : 0 < ξ) (hu : ξ * (127:ℝ)^3 ≤ c/8)
    (hn : 2 * ((L:ℝ)+3)^2 * Critical.slidingConstant * X β t ≤ c/8 * X β s)
    (hl : Good G q P β c d ξ H z D s L t y)
    {A B : ℝ} (hB : 0 ≤ B) (ha : B * level β t^2 ≤ A * mean G q P D y) :
    (B * level β s^2)^2 ≤ multiplier c d ξ H * A^2 * mean G q P (box (3*s)) y *
      chargeLoss G q P β s t D y := by
  have hm : 0 ≤ mean G q P D y :=
    div_nonneg (Finset.sum_nonneg fun _ _ => response_nonneg ..) (by positivity)
  have he := local_gain G q P hβ hq ht hs hD hL hc.le (mul_nonneg hd.le hm) hH hz hi hF
    hξ hu hl.bound hl.upper hn hl.lower hl.loss
  exact gain_price hc hd (sq_pos_of_pos (level_pos hβ ht)) hB ha he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump
end
