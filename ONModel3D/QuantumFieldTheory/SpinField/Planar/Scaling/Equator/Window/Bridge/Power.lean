module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Sample
import Mathlib.Tactic.GCongr

/-! One fixed ordinary-avoidance exponent suffices for all panels
beneath the precision cap. The number of rectangular components
is allowed to grow polynomially in the scale ratio. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge

noncomputable section

open Filter MeasureTheory
open Ramp
open Window.Prediction (Profile)
variable {C D T M N H K P Q ν : ℝ} {m : ℕ}

/-- A common power controlling table prices, the number of
rectangles, and the inverse width. -/
def degree (p q : ℕ) := 96*p + q + 1

/-- A sufficient fixed exponent for ordinary bridge avoidance. -/
def exponent (p q : ℕ) := degree p q * 6000

namespace Scale

theorem choose (ht : 5000 ≤ T) (hn : 1 ≤ N) (hnt : N ≤ T) (hc : 0 ≤ C)
    (hct : C ≤ T) (hd : 0 ≤ D) (hdt : D ≤ T) (hm : 0 ≤ M) (hmt : M ≤ T)
    (hb : Critical.pointDecayConstant ≤ T) (he : 1 ≤ Profile.tolerance C ν * T) :
    ∃ m : ℕ, Scale D C ν N M m ∧ (m:ℝ) ≤ T^10 := by
  have ht' : 1 ≤ T := hn.trans hnt
  let m : ℕ := ⌈T^9⌉₊
  have hl : T^9 ≤ (m:ℝ) := Nat.le_ceil _
  have hu : (m:ℝ) ≤ T^10 := by
    refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ T^9)).le.trans ?_
    have hs := one_le_pow₀ (n := 9) ht'
    calc
      _ ≤ T^9 * 2 := by linarith only [hs]
      _ ≤ T^9 * T := mul_le_mul_of_nonneg_left (by linarith only [ht]) (by positivity)
      _ = T^10 := (pow_succ ..).symm
  refine ⟨m,⟨hn,hm,?_,?_,?_⟩,hu⟩
  · refine le_trans (mul_le_mul (show 16 ≤ T by linarith only [ht]) hnt
      (by positivity) (by positivity)) ?_
    rw [← sq]
    exact (pow_le_pow_right₀ ht' (by decide : 2 ≤ 9)).trans hl
  · exact hb.trans ((le_self_pow₀ ht' (by decide : (9:ℕ) ≠ 0)).trans hl)
  have hp : 0 < Profile.tolerance C ν :=
    pos_of_mul_pos_left (zero_lt_one.trans_le he) (by positivity)
  calc
    _ = 12 * M * D^2 * C^2 := by ring
    _ ≤ T * T * T^2 * T^2 := by gcongr; linarith only [ht]
    _ = T^6 := by ring
    _ ≤ T^8 := pow_le_pow_right₀ ht' (by decide)
    _ ≤ Profile.tolerance C ν * T * T^8 := le_mul_of_one_le_left (by positivity) he
    _ = Profile.tolerance C ν * T^9 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hl hp.le

theorem charge (ht : 5000 ≤ T) (hc : 0 ≤ C) (hct : C ≤ T)
    (hd : 0 ≤ D) (hdt : D ≤ T) (hm : 0 ≤ M) (hmt : M ≤ T) (hu : (m:ℝ) ≤ T^10) :
    Bridge.cost C D M m ≤ T^187 := by
  have h₂ : 2 ≤ T := by linarith only [ht]
  have h₄ : 4 ≤ T := by linarith only [ht]
  have h₅ : 512 ≤ T := by linarith only [ht]
  have ht' : 0 ≤ T := hc.trans hct
  unfold Bridge.cost expense
  calc
    _ ≤ T * ((T*T*T)^8 * (T*T^10)^6)^2 * (T*T^2)^2 := by gcongr
    _ = T^187 := by ring

theorem discount (ht : 5000 ≤ T) (hq : 0 ≤ Q) (hqt : Q ≤ T)
    (hp : 0 ≤ P) (hpt : P ≤ T / T^6000)
    (hb : Bridge.cost C D M m ≤ T^187) :
    loss C D M m (T^200) P Q ≤ 1 / T := by
  have ht' : 1 ≤ T := by linarith only [ht]
  have ht'' : 0 < T := zero_lt_one.trans_le ht'
  have hh : 125 + 4500 * Q ≤ T^2 := by
    rw [sq]
    refine le_trans (b := 5000 * T) ?_ (mul_le_mul_of_nonneg_right ht ht''.le)
    linarith only [ht,hqt]
  have h₁ : (T^200)^25 * 125^2 * P ≤ 1 / T^195 := by
    have ha : 125 ≤ T := by linarith only [ht]
    calc
      _ ≤ (T^200)^25 * T^2 * (T / T^6000) := by gcongr
      _ = T^(5003:ℕ) / T^6000 := by rw [← mul_div_assoc]; ring
      _ ≤ 1 / T^195 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity),← pow_add,one_mul]
        exact pow_le_pow_right₀ ht' (by decide)
  have h₂ : 2 * (125 + 4500 * Q)^2 / T^200 ≤ 1 / T^195 := by
    have h₂t : 2 ≤ T := by linarith only [ht]
    calc
      _ ≤ T * (T^2)^2 / T^200 := by gcongr
      _ = 1 / T^195 := by
        rw [div_eq_div_iff (by positivity) (by positivity)]
        ring
  have ha : 2 * T^188 ≤ T^195 := by
    refine le_trans (mul_le_mul_of_nonneg_right (show 2 ≤ T by linarith only [ht])
      (by positivity)) ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ ht' (by decide)
  unfold loss
  refine le_trans (mul_le_mul hb (add_le_add h₁ h₂) (by positivity) (by positivity)) ?_
  rw [← add_div,← mul_div_assoc,div_le_div_iff₀ (by positivity) ht'',one_mul]
  exact (show T^187 * (1+1) * T = 2 * T^188 by ring).trans_le ha

end Scale

theorem powers_exact {μ : ProbabilityMeasure (SpinConfiguration 2)} (a : Calibration μ D C ν)
    (p q : ℕ) (hk : 0 ≤ K) :
    ∀ᶠ N : ℝ in atTop, ∃ (m : ℕ) (H : ℝ), 1 ≤ H ∧ Scale D C ν N (N^(96*p)) m ∧
      loss C D (N^(96*p)) m H (K / N^(exponent p q)) (N^q) ≤ 1 / N^(degree p q) := by
  have hp := a.profile.tolerance_pos
  filter_upwards [eventually_ge_atTop (5000:ℝ),eventually_ge_atTop D,eventually_ge_atTop C,
    eventually_ge_atTop Critical.pointDecayConstant,eventually_ge_atTop (1 / Profile.tolerance C ν),
    eventually_ge_atTop K] with N hn hd hc hb he hk'
  let T := N^(degree p q)
  have hn' : 1 ≤ N := by linarith only [hn]
  have hnt : N ≤ T := le_self_pow₀ hn' (by unfold degree; omega)
  have ht := hn.trans hnt
  have hm : N^(96*p) ≤ T := pow_le_pow_right₀ hn' (by unfold degree; omega)
  have hq : N^q ≤ T := pow_le_pow_right₀ hn' (by unfold degree; omega)
  have hct := hc.trans hnt
  have hdt := hd.trans hnt
  have ha := zero_le_one.trans a.one
  have hu := zero_le_one.trans a.profile.one
  have hv : 1 ≤ Profile.tolerance C ν * T := (div_le_iff₀' hp).mp (he.trans hnt)
  obtain ⟨m,hm',hs⟩ := Scale.choose ht hn' hnt hu hct ha hdt (by positivity) hm (hb.trans hnt) hv
  have hkp : K / N^(exponent p q) ≤ T / T^6000 := by
    rw [exponent,pow_mul]
    exact div_le_div_of_nonneg_right (hk'.trans hnt) (by positivity)
  refine ⟨m,T^200,one_le_pow₀ (hn'.trans hnt),hm',?_⟩
  exact Scale.discount ht (by positivity) hq (by positivity) hkp
    (Scale.charge ht hu hct ha hdt (by positivity) hm hs)

theorem powers {μ : ProbabilityMeasure (SpinConfiguration 2)} (a : Calibration μ D C ν)
    (p q : ℕ) (hk : 0 ≤ K) :
    ∀ᶠ N : ℝ in atTop, ∃ (m : ℕ) (H : ℝ), 1 ≤ H ∧ Scale D C ν N (N^(96*p)) m ∧
      loss C D (N^(96*p)) m H (K / N^(exponent p q)) (N^q) ≤ 1 / N := by
  filter_upwards [powers_exact a p q hk] with N h
  obtain ⟨m,H,hh,s,he⟩ := h
  have hn := s.large
  exact ⟨m,H,hh,s,he.trans (div_le_div_of_nonneg_left zero_le_one (by positivity)
    (le_self_pow₀ hn (by unfold degree; omega)))⟩

/-- Failure probability at one preassigned power yields any
fixed target power of the averaged entropy. The choice of exponent
is independent of the lattice radius and of the sampled plan. -/
theorem powers_order {μ : ProbabilityMeasure (SpinConfiguration 2)} (a : Calibration μ D C ν)
    (p q k : ℕ) (hk : 0 ≤ K) :
    ∀ᶠ N : ℝ in atTop, ∃ (m : ℕ) (H : ℝ), 1 ≤ H ∧ Scale D C ν N (N^(96*p)) m ∧
      loss C D (N^(96*p)) m H (K / N^(exponent p (q+k))) (N^q) ≤ 1 / N^k := by
  filter_upwards [powers_exact a p (q+k) hk] with N h
  obtain ⟨m,H,hh,s,he⟩ := h
  have hn := s.large
  have hq := pow_le_pow_right₀ hn (show q ≤ q+k by omega)
  have hd := pow_le_pow_right₀ hn (show k ≤ degree p (q+k) by unfold degree; omega)
  refine ⟨m,H,hh,s,le_trans ?_ (he.trans (div_le_div_of_nonneg_left zero_le_one
    (by positivity) hd))⟩
  unfold loss
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (zero_le_one.trans hh))) ?_
  · exact pow_le_pow_left₀ (by positivity)
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hq (by norm_num))) _
  unfold cost
  positivity

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge
