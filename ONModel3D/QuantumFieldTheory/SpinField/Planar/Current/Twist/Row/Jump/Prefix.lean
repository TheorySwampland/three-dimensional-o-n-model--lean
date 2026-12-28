module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Retain

/-! Combine the two deletions with the ordinary Gram estimate.
The other endpoint needs a two-label loss inequality only when it
is distant and its actual sum meets the retained threshold. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump

open NonGaussian.Bridge StatisticalMechanics.PhaseDiagram Decay.Radial
open Scaling.Thermal Scaling.Thermal.Length
open Scaling.Thermal.Length.Arrival (four)
open Scaling.Thermal.Length.Weak.Lower (bad)
open NonGaussian (betaChi)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (G : NonGaussian.Bridge.Graph I E) (q : I → ℝ) (P : Site → I)
    {β a c ξ H U : ℝ} {s t L : ℕ} {z : Site} {D : Finset Site} {y : I}

def TwoLabel (q : I → ℝ) (P : Site → I) (y : I) (D : Finset Site)
    (β ξ H : ℝ) (z : Site) (s L t : ℕ) : Prop :=
  ∀ v ∈ box (3*s), L*t ≤ rad (v-z) →
    ξ * D.card * guide β z v ≤ total G q P D v →
      (∑ i ∈ D, ∑ j ∈ D, four G y (P v) (P i) (P j) q) ≤ H * loss G q D P y (P v)

theorem retained (hβ : β ∈ Set.Ioc 0 betaChi) (hξ : 0 < ξ) (hD : D.Nonempty)
    (hL : 6 ≤ L) (hi : ∀ i ∈ D, i-z ∈ box (3*t))
    (hh : ∀ i ∈ D, ∀ v ∈ box (3*s),
      response G q (P i) (P v) ≤ 2 * spinTwoPoint (XY.freeState β) (v-i))
    (hl : TwoLabel G q P y D β ξ H z s L t)
    (v : Site) (hv : v ∈ selected G q P β ξ D s L t z) :
    Retained G q D P (2 / ξ) H y (P v) := by
  obtain ⟨hv',hr,hg⟩ := Finset.mem_filter.mp hv
  have he : (∑ i ∈ D, response G q (P v) (P i)) = total G q P D v :=
    Finset.sum_congr rfl fun i _ => response_comm ..
  refine ⟨?_,?_,hl v hv' hr hg⟩
  · rw [he]
    exact lt_of_lt_of_le (mul_pos (mul_pos hξ (Nat.cast_pos.mpr hD.card_pos))
      (guide_pos hβ z v)) hg
  intro i h
  rw [response_comm, he, div_mul_eq_mul_div, le_div_iff₀ hξ]
  have hu := (hh i h v hv').trans (mul_le_mul_of_nonneg_left
    (guide_upper hβ (hi i h) ((Nat.mul_le_mul_right t hL).trans hr)) zero_le_two)
  linarith only [hg,mul_le_mul_of_nonneg_right hu (mul_nonneg
    (Nat.cast_nonneg (α := ℝ) D.card) hξ.le)]

theorem prefix_gain (hβ : β ∈ Set.Ioc 0 betaChi) (hq : 0 ≤ q)
    (hs : 1 ≤ s) (hD : D.Nonempty) (hL : 6 ≤ L)
    (hc : 0 ≤ c) (ha : 0 ≤ a) (hU : 0 ≤ U) (hH : 0 ≤ H)
    (hz : z ∈ box (2*s)) (hi : ∀ i ∈ D, i-z ∈ box (3*t))
    (hξ : 0 < ξ) (hu : ξ * (127:ℝ)^3 ≤ c/8)
    (hb : ((bad G q P D s (c * X β s)).card:ℝ) ≤ D.card / 2)
    (hh : ∀ i ∈ D, ∀ v ∈ box (3*s),
      response G q (P i) (P v) ≤ 2 * spinTwoPoint (XY.freeState β) (v-i))
    (hn : 2 * X β ((L+3)*t) ≤ c/8 * X β s)
    (hr : ∀ i ∈ D, ∑ j ∈ D, response G q (P i) (P j) ≤ U * D.card)
    (hy : ∀ i ∈ D, a ≤ response G q y (P i))
    (hl : TwoLabel G q P y D β ξ H z s L t) :
    (a * share c β s)^2 ≤ mean G q P (box (3*s)) y *
      (2 * (2/ξ) * U * H * meanLoss G q D P P (box (3*s)) y) := by
  have hF : (box (3*s)).Nonempty := ⟨0, mem_box_iff.mpr (by simp)⟩
  have hv := selected_bound G q P hβ hs hc hz hi hξ.le hu hb hh hn
  have hp : 0 ≤ share c β s := mul_nonneg (by positivity)
    (div_nonneg (positive hβ s).le (by positivity))
  exact window G q D P P hq hD hF (by positivity) hU hH ha hp hr
    (selected_subset G q P) (retained G q P hβ hξ hD hL hi hh hl) hy hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump
end
