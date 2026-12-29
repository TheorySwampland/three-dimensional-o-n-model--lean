module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Amplitude.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Forward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Penalty
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Reverse
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Forward.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The radius of the outer window is fixed before the accuracy.
Choose the holding time next, then the separation and the reverse
cost. The inner radius may depend on that cost. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving

open Filter Scaling.Record Thermal.Length
open Current.Twist.Row.Aperture.Saving.Forward (fourth)

variable {γ : ℕ → ℝ} {u : ℕ → ℕ} {M : ℝ}

theorem saving (hb : Bounds) (h : Plateau γ u M) (hM : 0 < M)
    (V : Contact.Annulus) (hm : 20 ≤ V.a * 2^V.L) (hlate : Late (row h) V u) :
    Mark.Saving (row h) V u := by
  obtain ⟨U,hU,ho⟩ := occupation hb.density hb.hc hb.powers.growth
    (inv_pos.mpr hb.hC) hb.hη hb.hη' hm
  filter_upwards [eventually_ge_atTop V.L,penalty hb h hM V hm hlate,
    Reverse.estimate hb h hM V hm] with k hk ht hr ε he
  obtain ⟨τ,hτ,hp⟩ := ht (ε / U) (div_pos he hU)
  obtain ⟨l,hp',hr'⟩ := (hp.and hr).exists
  obtain ⟨C,hC,hB⟩ := hr' τ hτ
  have hf := Forward.estimate hb h hM V hm (ε / (C / ε)) (by positivity)
  obtain ⟨d,hd,hP,hF,hB'⟩ :=
    ((eventually_ge_atTop (max l (k+2))).and (hp'.and (hf.and hB))).exists
  obtain ⟨hld,hkd⟩ := max_le_iff.mp hd
  refine ⟨d,?_⟩
  filter_upwards [h.large.eventually (eventually_ge_atTop d),
    h.short.eventually_le_const one_pos,hP,hF,hB'] with n hn hw hP' hF' hB''
  have hL := fourth hkd hn
  have hl : (2:ℝ)^(u n-d) ≤ (2:ℝ)^(u n-l) := pow_le_pow_right₀ one_le_two (by omega)
  have hS := Contact.inside_scale hm (show u n-k+V.L ≤ u n by omega)
  have hz : 0 < (2:ℝ)^(u n-k) := by positivity
  filter_upwards [hP',hF',hB''] with N hT hF'' hR
  have hO := ho (row h n) (u n) (by omega) hw N
  exact Amplitude.reverse_of_pair (row h n) hU he hL hl
    (by linarith only [hS,hz]) (by linarith only [hS,hL,hz]) hO hT hC hF'' hR

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving
