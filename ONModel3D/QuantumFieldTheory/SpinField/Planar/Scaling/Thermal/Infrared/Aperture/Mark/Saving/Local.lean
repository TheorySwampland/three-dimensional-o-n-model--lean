module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Local.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Window.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Power.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Forward.Scale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose the displacement and the observation window before
the temperature and the volume. A bounded dyadic history pays for
both the quarter-scale labels and the remaining axial ratio. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Local

open Filter NonGaussian StatisticalMechanics.PhaseDiagram Scaling.Record
open NonGaussian.Threshold (axial)
open NonGaussian.Qualification (amplitude)
open Thermal.Length
open Current.Twist.Row.Aperture.Saving
open Current.Twist.Row.Aperture.Saving.Forward (room contract quarter)
open scoped ENNReal

variable {τ : Length.Band} {N j s K r : ℕ} {x y : Cell N} {L t S C F D : ℝ}
local notation "ν" => XY.freeState τ

theorem Ready.charges (h : Ready τ x y L t S s r K C) (hC : 0 < C) (hD : 0 < D)
    (hb : amplitude ν (r/4) ≤ D * amplitude ν (2^j))
    (hf : axial ν r ≤ F * axial ν s) :
    Charges τ x y L t S r j (max (24*C*D^3*F) (96*C*D^4*F^2)) := by
  have hs := (Length.Return.Active.band τ).axial_pos s
  have hr := (Length.Return.Active.band τ).axial_pos r
  have ha := (Length.Return.Active.band τ).amplitude_pos (r/4)
  have hj := (Length.Return.Active.band τ).amplitude_pos (2^j)
  have ht := (div_le_iff₀ hs).mpr hf
  constructor
  · intro a h₁ u v hu hv
    refine (h.single h₁ hu hv).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right ?_ (add_nonneg hr.le ((Length.Return.Active.band τ).twoPoint_nonneg _))))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hb 3) (by positivity))
      ht (by positivity) (by positivity)).trans_eq (by ring)
  intro a h₁ c h₂ hac
  refine (h.paired h₁ h₂ hac).trans (ENNReal.ofReal_le_ofReal
    (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))))
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hb 4) (by positivity))
    (pow_le_pow_left₀ (by positivity) ht 2) (by positivity) (by positivity)).trans_eq (by ring)

theorem local_charges (hb : Bounds) (V : Contact.Annulus) (l : ℕ) :
    ∃ d : ℕ, ∃ C > (0:ℝ), ∀ᶠ j : ℕ in atTop, ∀ τ : Length.Band,
      (2:ℝ)^j * Thermal.m τ ≤ 1 → ∀ᶠ N : ℕ in atTop,
      ∀ x y : Cell N, x.val ∈ Contact.region V j → ∀ L S : ℝ,
      L ≤ (2:ℝ)^(j-l)/4 → (2:ℝ)^(j-l) ≤ S → S ≤ (2:ℝ)^j → dist y.val x.val ≤ L →
        Charges τ x y L (2^(j-l)) S (2^(j-d)) j C := by
  obtain ⟨K,hK,hshort⟩ := Length.Interior.enlargement
  obtain ⟨k,_,C,hC,hprice⟩ := Price.uniform
  obtain ⟨e,he⟩ := pow_unbounded_of_one_lt (4*K) (show (1:ℕ) < 2 by decide)
  obtain ⟨f,hf⟩ := pow_unbounded_of_one_lt (k+2) (show (1:ℕ) < 2 by decide)
  let d := l+e+f
  let D := hb.D * ((2:ℝ)^(d+2))^2
  have hD : 0 < D := mul_pos (zero_lt_one.trans_le hb.hD) (by positivity)
  obtain ⟨F,hF,hu⟩ := Window.past hb d
  have hpC := zero_lt_one.trans_le hC
  have hpF := zero_lt_one.trans_le hF
  refine ⟨d,max (24*C*D^3*F) (96*C*D^4*F^2),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (d+2)] with j hj τ hv
  have hK' : Shrink τ K := ⟨hK,hshort K le_rfl _ (in_band τ.property)⟩
  let s : ℕ := 2^(j-(l+e))
  have hj' : l+e+f+2 ≤ j := hj
  have hgap : ((K*s : ℕ):ℝ) ≤ (2:ℝ)^(j-l)/4 := by
    rw [le_div_iff₀' (by norm_num)]
    have ht := contract he.le (show l+e ≤ j by omega)
    rw [Nat.mul_assoc] at ht
    exact_mod_cast ht
  have hratio : axial (XY.freeState τ) (2^(j-d)) ≤ F * axial (XY.freeState τ) s :=
    (hu τ j (by omega) hv).trans (mul_le_mul_of_nonneg_left
      ((Length.Return.Active.band τ).regular.axial_antitone (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..))) hpF.le)
  have hprev : amplitude (XY.freeState τ) (2^(j-d)/4) ≤ D * amplitude (XY.freeState τ) (2^j) := by
    rw [quarter hj]
    have hp := Power.quadratic τ (hb.record τ j hv) (show j-(d+2) ≤ j by omega)
    rw [show (2:ℝ)^j = (2:ℝ)^(j-(d+2))*2^(d+2) by rw [← pow_add,Nat.sub_add_cancel hj],
      mul_div_cancel_left₀ _ (by positivity)] at hp
    exact hp
  filter_upwards [room V j (K*s)] with N hN x y hx L S hl ht hS hy
  refine Ready.charges (s := s) (K := K) ?_ hpC hD hprev hratio
  refine ⟨hK',by unfold s; positivity,hgap,⟨remote hK' hgap,hl,ht,hy⟩,?_,
    hprice τ (by positivity) (contract hf.le (show l+e+f ≤ j by omega))⟩
  intro a ha
  exact hN x.val hx a.val ((Finset.mem_filter.mp ha).2.2.le.trans hS)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Local
end
