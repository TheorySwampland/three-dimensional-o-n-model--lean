module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Forward.Hit

/-! For a fixed positive endpoint margin, the price of an inner
hit can be made arbitrarily small on the flat sequence. The two
endpoints as well as the residual table are selected after the
free volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Forward

open Filter NonGaussian Bridge StatisticalMechanics.PhaseDiagram Scaling.Record
open NonGaussian.Threshold (axial axial_pos betaChi_pos free_at_chi)
open NonGaussian.Qualification (amplitude amplitude_pos)
open Scaling.Record.Axis (volumeWeight)
open scoped ENNReal Classical

local notation "ν" => XY.freeState betaChi
local notation "G" N => freeGraph betaChi_pos.le (box N)

variable {N j i k q B : ℕ} {x a b : Cell N} {p A K C M ε : ℝ}
variable {u : ℕ → ℕ}

theorem amplitude_loss (hM : 0 < M) (hf : Contact.Flat ν u M)
    (hu : Tendsto u atTop atTop) (hC : 0 < C) (he : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, ∀ᶠ n in atTop,
      C * amplitude ν (2^(u n)) ≤ ε * amplitude ν (2^(u n-q)) := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)
  filter_upwards [ht.eventually_ge_atTop (C * Real.sqrt M / ε)] with q hq
  filter_upwards [hu.eventually (eventually_ge_atTop q),hf q] with n hn hw
  have hd := Cover.amplitude_drop free_at_chi hM hn hw
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^q)
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left hd hC.le).trans ?_
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp hq) (amplitude_pos free_at_chi _).le

theorem loss_of_hit (he : 0 < ε) (h : Cover.hit N i x.val (a.val,b.val) ≤
    ENNReal.ofReal (ε * axial ν (2^j))) {f : Cell N → ℝ} (hf : Kept (ball x.val (2^i)) 1 f) :
    response (G N) 1 a b ≤ ε * axial ν (2^j) + response (G N) f a b := by
  have hp := mul_pos he (axial_pos free_at_chi (2^j))
  have hs := response_nonneg (G N) f a b
  apply (ENNReal.ofReal_le_ofReal_iff (add_nonneg hp.le hs)).mp
  rw [ENNReal.ofReal_add hp.le hs]
  exact (response_loss i x.val a b hf).trans (add_le_add h le_rfl)

theorem loss (hp : 3/2 < p) (hA : 0 < A) (hg : ∀ R, Charge.Regular (boxSum ν) p A R)
    (hB : 10 ≤ B) (hK : 0 < K) (hh : Contact.TimeBound ν B K)
    (hw : ∃ D > (0:ℝ), ∀ i j : ℕ, i ≤ j → volumeWeight ν i ≤ D * volumeWeight ν j)
    (V : Contact.Annulus) (hM : 0 < M) (hf : Contact.Flat ν u M) (hu : Tendsto u atTop atTop)
    (k : ℕ) (he : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, ∀ᶠ n in atTop, ∀ᶠ N : ℕ in atTop,
      ∀ x a b : Cell N, x.val ∈ Contact.region V (u n) →
      2*(2:ℝ)^(u n-k) ≤ dist a.val x.val → 2*(2:ℝ)^(u n-k) ≤ dist b.val x.val →
      ∀ f, Kept (ball x.val (2^(u n-q))) 1 f →
      response (G N) 1 a b ≤ ε * axial ν (2^(u n)) + response (G N) f a b := by
  obtain ⟨C,hC,h⟩ := pair_bound hp hA hg hw k
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt B (show (1:ℕ) < 2 by decide)
  filter_upwards [eventually_ge_atTop (k+d),
    amplitude_loss hM hf hu (by positivity : 0 < K*21^3*C) he] with q hq hl
  filter_upwards [hu.eventually (eventually_ge_atTop (max q (k+2))),hl] with n hn hl'
  have hgap : B*(2:ℝ)^(u n-q) ≤ 2^(u n-k) := by
    have h₁ : B*(2:ℕ)^(u n-q) ≤ 2^(u n-k) :=
      (Nat.mul_le_mul_left B (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left hq (u n)))).trans
        (contract hd.le (show k+d ≤ u n by omega))
    exact_mod_cast h₁
  filter_upwards [hh (u n-q),room V (u n) (B*2^(u n-q))] with N ht hN x a b hx ha hb f hf'
  refine loss_of_hit he ?_ hf'
  have hv := hN x.val hx x.val (by rw [dist_self]; positivity)
  have hs := hit_charge hB hK hC (ht x.val) hv (h (u n) (by omega)) hgap ha hb
  have hi := amplitude_pos free_at_chi (2^(u n-q))
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hi).ne' ENNReal.ofReal_ne_top).mp
  rw [← ENNReal.ofReal_mul hi.le]
  exact hs.trans (ENNReal.ofReal_le_ofReal
    ((mul_le_mul_of_nonneg_right hl' (axial_pos free_at_chi _).le).trans_eq (by ring)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Forward
end
