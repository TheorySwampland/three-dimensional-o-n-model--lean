module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Prefix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Lower

/-! Local lower bound before integrating over the selected windows.
The small-scale cost depends only on the sliding constant, not on the
diameter or the position of the retained set. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump

open NonGaussian.Bridge StatisticalMechanics.PhaseDiagram Decay.Radial
open Scaling.Thermal Scaling.Thermal.Length
open Scaling.Thermal.Length.Weak (level level_sq)
open Scaling.Thermal.Length.Weak.Lower (bad)
open NonGaussian (betaChi)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (G : NonGaussian.Bridge.Graph I E) (q : I → ℝ) (P : Site → I)
    {β a c ξ H : ℝ} {s t L : ℕ} {z : Site} {D : Finset Site} {y : I}

theorem local_gain (hβ : β ∈ Set.Ioc 0 betaChi) (hq : 0 ≤ q)
    (ht : 1 ≤ t) (hs : t ≤ s) (hD : (t:ℝ)^3 ≤ D.card) (hL : 6 ≤ L)
    (hc : 0 ≤ c) (ha : 0 ≤ a) (hH : 0 ≤ H)
    (hz : z ∈ box (2*s)) (hi : ∀ i ∈ D, i-z ∈ box (3*t)) (hF : D ⊆ box (3*s))
    (hξ : 0 < ξ) (hu : ξ * (127:ℝ)^3 ≤ c/8)
    (hb : 2 * ((bad G q P D s (c * X β s)).card:ℝ) * (s:ℝ)^2 ≤ D.card * (t:ℝ)^2)
    (hh : ∀ i ∈ D, ∀ v ∈ box (3*s),
      response G q (P i) (P v) ≤ 2 * spinTwoPoint (XY.freeState β) (v-i))
    (hn : 2 * ((L:ℝ)+3)^2 * Critical.slidingConstant * X β t ≤ c/8 * X β s)
    (hy : ∀ i ∈ D, a ≤ response G q y (P i))
    (hl : TwoLabel G q P y D β ξ H z s L t) :
    (a * (c/1372 * level β s^2))^2 ≤ mean G q P (box (3*s)) y *
      (2 * (2/ξ) * (72 * Critical.slidingConstant * level β t^2) * H *
        meanLoss G q D P P (box (3*s)) y) := by
  have hp : 0 < (s:ℝ) := Nat.cast_pos.mpr (ht.trans hs)
  have hD' : D.Nonempty := Finset.card_pos.mp (Nat.cast_pos (α := ℝ) |>.mp
    ((pow_pos (Nat.cast_pos.mpr ht) 3).trans_le hD))
  have h₀ : ((bad G q P D s (c * X β s)).card:ℝ) ≤ D.card / 2 := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hp)
    have hd := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) t) (Nat.cast_le.mpr hs) 2)
      (Nat.cast_nonneg (α := ℝ) D.card)
    linarith only [hb,hd]
  have h₁ := scale hβ ht (by omega : 1 ≤ L+3)
  push_cast at h₁
  have h₂ : 2 * X β ((L+3)*t) ≤ c/8 * X β s := by linarith only [h₁,hn]
  have h₃ := upper G q P hβ ht hD hi (fun i h j k => hh i h j (hF k))
  have h₄ := Critical.slidingConstant_pos
  have h₅ := positive hβ t
  rw [level_sq hβ,level_sq hβ]
  exact prefix_gain G q P hβ hq (ht.trans hs) hD' hL hc ha (by positivity) hH
    hz hi hξ hu h₀ hh h₂ h₃ hy hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump
