module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Forward.Hit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Excursion.Sum

/-! For a fixed positive endpoint margin, the price of an inner
hit can be made arbitrarily small on the flat sequence. The two
endpoints as well as the residual table are selected after the
free volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Forward

open Current.Twist.Row.Aperture.Saving (Cell ball Kept)
open Thermal.Length
open Filter NonGaussian Bridge StatisticalMechanics.PhaseDiagram Scaling.Record
open NonGaussian.Threshold (axial)
open NonGaussian.Qualification (amplitude)
open scoped ENNReal Classical

variable {τ : Length.Band}
local notation "ν" => XY.freeState τ
local notation "G" N => Clock.graph τ N

variable {N j i k q B : ℕ} {x a b : Cell N} {p A K C M ε : ℝ}
variable {u : ℕ → ℕ} {γ : ℕ → ℝ}
open Current.Twist.Row.Aperture.Saving.Forward (contract room)

theorem amplitude_loss (h : Plateau γ u M) (hM : 0 < M)
    (hC : 0 < C) (he : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, ∀ᶠ n in atTop,
      C * amplitude (XY.freeState (γ n)) (2^(u n)) ≤
        ε * amplitude (XY.freeState (γ n)) (2^(u n-q)) := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)
  filter_upwards [ht.eventually_ge_atTop (C * Real.sqrt M / ε)] with q hq
  filter_upwards [h.large.eventually (eventually_ge_atTop q),h.flat q] with n hn hw
  have hd := Excursion.amplitude_drop (row h n) hM hn hw
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^q)
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left hd hC.le).trans ?_
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp hq)
    ((Return.Active.band (row h n)).amplitude_pos _).le

theorem loss_of_hit (he : 0 < ε) (h : Delay.hit τ N i x.val (a.val,b.val) ≤
    ENNReal.ofReal (ε * axial ν (2^j))) {f : Cell N → ℝ} (hf : Kept (ball x.val (2^i)) 1 f) :
    response (G N) 1 a b ≤ ε * axial ν (2^j) + response (G N) f a b := by
  have hp := mul_pos he ((Return.Active.band τ).axial_pos (2^j))
  have hs := response_nonneg (G N) f a b
  apply (ENNReal.ofReal_le_ofReal_iff (add_nonneg hp.le hs)).mp
  rw [ENNReal.ofReal_add hp.le hs]
  exact (response_loss i x.val a b hf).trans (add_le_add h le_rfl)

theorem loss (hb : Bounds) (h : Plateau γ u M) (hM : 0 < M) (V : Contact.Annulus)
    (k : ℕ) (he : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, ∀ᶠ n in atTop, ∀ᶠ N : ℕ in atTop,
      ∀ x a b : Cell N, x.val ∈ Contact.region V (u n) →
      2*(2:ℝ)^(u n-k) ≤ dist a.val x.val → 2*(2:ℝ)^(u n-k) ≤ dist b.val x.val →
      ∀ f, Kept (ball x.val (2^(u n-q))) 1 f →
      response (Clock.graph (row h n) N) 1 a b ≤
        ε * axial (XY.freeState (γ n)) (2^(u n)) + response (Clock.graph (row h n) N) f a b := by
  obtain ⟨C,hC,hh⟩ := pair_bound hb k
  have hK := hb.hK
  filter_upwards [eventually_ge_atTop (k+4),
    amplitude_loss h hM (by positivity : 0 < hb.K*21^3*C) he] with q hq hl
  filter_upwards [h.large.eventually (eventually_ge_atTop q),hl,h.short.eventually_le_const one_pos]
    with n hn hl' hm
  have hgap : (11:ℕ)*(2:ℝ)^(u n-q) ≤ 2^(u n-k) := by
    have h₁ : 11*(2:ℕ)^(u n-q) ≤ 2^(u n-k) :=
      (Nat.mul_le_mul_left 11 (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left hq (u n)))).trans
        (contract (K := 11) (d := 4) (by decide) (show k+4 ≤ u n by omega))
    exact_mod_cast h₁
  have hsmall := dyadic_mono (in_band (h.band n)) (Nat.sub_le (u n) q) hm
  filter_upwards [hb.hit (row h n) _ hsmall,room V (u n) (11*2^(u n-q))]
    with N ht hN x a b hx ha ha' f hf'
  refine loss_of_hit he ?_ hf'
  have hv := hN x.val hx x.val (by rw [dist_self]; positivity)
  have hs := hit_charge (by decide : 10 ≤ 11) hK hC (ht x.val) hv
    (hh (row h n) (u n) (by omega) hm) hgap ha ha'
  have hν := Return.Active.band (row h n)
  have hi := hν.amplitude_pos (2^(u n-q))
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hi).ne' ENNReal.ofReal_ne_top).mp
  rw [← ENNReal.ofReal_mul hi.le]
  exact hs.trans (ENNReal.ofReal_le_ofReal
    ((mul_le_mul_of_nonneg_right hl' (hν.axial_pos (2^(u n))).le).trans_eq (by simp only [row]; ring)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Forward
end
