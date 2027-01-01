module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Interpolate.Arc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sum positive-side estimates over nested approximation radii while retaining the real amplitude. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Filter
open Source.Expansion (Series)
open scoped Topology

namespace Interpolate

variable {C D K p q h t ε : ℝ} {f u : ℝ → ℝ}


def Slot (C p r : ℝ) (f g : ℝ → ℝ) :=
  Series (C*r^(-p)) g ∧ ∀ t ∈ Icc (0:ℝ) (1/2), |g t-f t| ≤ C*r

theorem step (hp : 0 < p) (he : 0 < ε) :
    ∃ A ≥ (1:ℝ), ∀ {r C : ℝ} {f g : ℝ → ℝ}, 0 ≤ C → r ∈ Ioc (0:ℝ) 1 →
      Slot C p r f g →
      ((∀ t ∈ Icc (0:ℝ) (1/2), |f t| ≤ C*(2*r)) → Increment (A*C*r^(1-ε)) g) ∧
      (∀ h, Slot C p (2*r) f h → Increment (A*C*r^(1-ε)) (fun t => g t - h t)) := by
  obtain ⟨A,hA,ha⟩ := single p he
  refine ⟨3*A,by linarith only [hA],?_⟩
  intro r C f g hc hr h
  have hi := hr.1
  rw [show 3*A*C=A*(3*C) by ring]
  constructor
  · intro hm
    refine ha (by positivity) hr (h.1.mono ?_) ?_
    · exact mul_le_mul_of_nonneg_right (by linarith only [hc]) (by positivity)
    intro t ht
    linarith only [h.2 t ht,hm t ht,abs_sub_abs_le_abs_sub (g t) (f t)]
  intro k hk
  refine ha (by positivity) hr ((h.1.sub hk.1).mono ?_) ?_
  · have hh := mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_nonpos hi (show r ≤ 2*r by linarith only [hi])
        (neg_nonpos.mpr hp.le)) hc
    linarith only [hh,show 0 ≤ C*r^(-p) by positivity]
  intro t ht
  have ht' := abs_sub_le (g t) (f t) (k t)
  rw [abs_sub_comm (f t) (k t)] at ht'
  linarith only [h.2 t ht,hk.2 t ht,ht']

theorem partial_bound (hp : 0 < p) (he : ε ∈ Ioo (0:ℝ) 1) :
    ∃ A ≥ (1:ℝ), ∀ {D C : ℝ} {f : ℝ → ℝ}, 0 ≤ C → D ∈ Ioc (0:ℝ) 1 →
      Controlled C p f → (∀ t ∈ Icc (0:ℝ) (1/2), |f t| ≤ C*D) →
      ∀ r ∈ Ioc (0:ℝ) D, ∀ g, Slot C p r f g → Increment (A*C*D^(1-ε)) g := by
  obtain ⟨A,hA,ha⟩ := step hp he.1
  let q := (2:ℝ)^(1-ε)
  have hq : 1 < q := one_lt_rpow (by norm_num) (sub_pos.mpr he.2)
  let B := A/(q-1)
  have hB : 0 < B := div_pos (zero_lt_one.trans_le hA) (sub_pos.mpr hq)
  have hb : A+B = B*q := by
    have hh := div_mul_cancel₀ A (sub_pos.mpr hq).ne'
    unfold B
    linarith only [hh]
  refine ⟨A+B,by linarith only [hA,hB],?_⟩
  intro D C f hC hD hc hm
  have hs (n : ℕ) : ∀ r ∈ Ioc (0:ℝ) D, D ≤ 2^n*r → ∀ g, Slot C p r f g →
      Increment ((A+B)*C*D^(1-ε)-B*C*r^(1-ε)) g := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro r hr hn g hg
      have hu := hr.1
      obtain ⟨hb₀,hb₁⟩ := ha hC ⟨hu,hr.2.trans hD.2⟩ hg
      by_cases ht : D ≤ 2*r
      · refine (hb₀ fun t h => (hm t h).trans (mul_le_mul_of_nonneg_left ht hC)).mono ?_
        have hv := mul_le_mul_of_nonneg_left
          (rpow_le_rpow hu.le hr.2 (sub_nonneg.mpr he.2.le))
          (show 0 ≤ (A+B)*C by have := zero_lt_one.trans_le hA; positivity)
        linarith only [hv]
      have hi : 2*r ∈ Ioc 0 D := ⟨by positivity,le_of_not_ge ht⟩
      obtain ⟨k,hk⟩ := hc _ ⟨hi.1,hi.2.trans hD.2⟩
      have hn' : 0 < n := by
        by_contra! h
        rw [show n = 0 by omega,pow_zero,one_mul] at hn
        exact ht (by linarith only [hn,hu])
      have hn'' : D ≤ 2^(n-1)*(2*r) := by
        rwa [← mul_assoc,← pow_succ,Nat.sub_add_cancel hn']
      have hv := ih (n-1) (by omega) _ hi hn'' k hk
      refine (hv.add (hb₁ k hk)).mono ?_
      rw [mul_rpow (by norm_num : (0:ℝ) ≤ 2) hu.le]
      unfold q at hb
      linarith only [congrArg (fun a => a*C*r^(1-ε)) hb]
  intro r hr g hg
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (D/r) (by norm_num : (1:ℝ)<2)
  refine (hs n r hr ((div_lt_iff₀ hr.1).mp hn).le g hg).mono ?_
  exact sub_le_self _ (mul_nonneg (mul_nonneg hB.le hC) (rpow_nonneg hr.1.le _))

end Interpolate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
