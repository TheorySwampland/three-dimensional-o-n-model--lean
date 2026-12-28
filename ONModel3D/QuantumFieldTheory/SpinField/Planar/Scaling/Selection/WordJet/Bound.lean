module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Table
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A quantitative estimate at a common finite depth. The constant
raised to the length of the word depends only on second moments of
zero-order predictions. Both high degrees are chosen later. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Table

open Finset PowerSeries

variable {t : Table} {C r δ W e : ℝ} {m d : ℕ}

/-- Only the stationary second moment of the whole word and moving
second moments of zero-degree subwords are needed here. -/
structure Second (t : Table) (C : ℝ) : Prop where
  one : 1 ≤ C
  actual : Subword t.atoms t.q t.legs (fun x i => |coeff 0 (t.leg x i).f|) C
  stationary : ∑ x ∈ t.atoms, t.p x * t.target x ^ 2 ≤ (C ^ t.legs.card)^2

/-- From raw (unconditioned) table errors and fixed moments to the
difference of a stationary word and a moving truncated word. -/
theorem bound (h : Second t C) (hr : 1 ≤ r) (hδ : (r⁻¹)^(m+1) ≤ δ)
    (hsmall : δ ≤ 1/16) (hu : 84 * δ * r ≤ 1) (he : 0 ≤ e) (hw : 0 ≤ W)
    (hd : 0 < d)
    (hv : t.variation m + t.moment m r d / r^d ≤ δ * (e^4 / 3))
    (ha : t.moment m r (4*m) ≤ W^4) :
    |(∑ j ∈ range (m+1), t.term j) - t.prediction| ≤
      84 * δ * r * (6*C)^(t.legs.card+1) + e^2 * C^t.legs.card +
        (m+1 : ℝ) * (e * W * (2*C)^(t.legs.card+1)) := by
  classical
  have hpos := zero_lt_one.trans_le hr
  have hd' := (pow_pos (inv_pos.mpr hpos) _).trans_le hδ
  obtain ⟨g, hg, hq, hp, hgood⟩ := moment_trim hd hpos t.q_nonneg
    (fun x _ => zero_le_one.trans (t.one_le_size m r x)) (t.cost_nonneg m)
    (t.cover hr m hd) hd' (hsmall.trans (by norm_num)) hv
  have hy x hx := t.good hr hδ hsmall x (hg hx) (hgood x hx).1 (hgood x hx).2.1 (hgood x hx).2.2
  have hle : (r⁻¹)^(m+1) ≤ 84 * δ * r :=
    hδ.trans ((by linarith only [hd'] : δ ≤ 84 * δ).trans (le_mul_of_one_le_right
      (by positivity) hr))
  have hc := zero_le_one.trans h.one
  have hp' : ∑ x ∈ t.atoms \ g, t.p x ≤ e^4 := hp.trans_eq (by ring)
  have hq' : ∑ x ∈ t.atoms \ g, t.q x ≤ e^4 :=
    hq.trans (div_le_self (by positivity) (by norm_num))
  rw [abs_sub_comm, term_sum, ← card_insertNone]
  exact transfer (N := realNorm) (by simp) hr hle hu (AddMonoidHom.id ℝ)
    (fun x => (realNorm_eq x).symm.le) hg t.q_nonneg h.one (t.subword h.one h.actual)
    (fun x hx i _ => (t.baseline_eq x hx i).le)
    (fun x hx i hi => (hy x hx i hi).1) (fun x hx i hi => (hy x hx i hi).2)
    (fun x hx => t.change x (hgood x hx).1) he hw hq' (fun x _ => t.one_le_size _ _ x)
    (fun x _ => t.positive hr m x) ha
    (stationary_tail t.p_nonneg (pow_nonneg hc _) hp' h.stationary)

section Power

variable {b R K : ℕ} {s : ℝ}

private theorem cutoff (hs : 0 < s) (hs' : s ≤ 1/100) (hk : 3 ≤ K)
    (hv : t.variation m ≤ s^(6*K))
    (ha : t.moment m s⁻¹ (6*K) ≤ (s⁻¹)^2) :
    t.variation m + t.moment m s⁻¹ (6*K) / (s⁻¹)^(6*K) ≤ s^K * ((s^K)^4 / 3) := by
  have hu : s ≤ 1 := hs'.trans (by norm_num)
  have h₁ := hv.trans (pow_le_pow_of_le_one hs.le hu (show 5*K+1 ≤ 6*K by omega))
  have h₂ : t.moment m s⁻¹ (6*K) / (s⁻¹)^(6*K) ≤ s^(5*K+1) := by
    rw [inv_pow, div_inv_eq_mul]
    refine (mul_le_mul_of_nonneg_right ha (pow_nonneg hs.le _)).trans ?_
    rw [inv_pow, inv_mul_le_iff₀ (by positivity), ← pow_add]
    exact pow_le_pow_of_le_one hs.le hu (by omega)
  refine (add_le_add h₁ h₂).trans ?_
  rw [← mul_div_assoc, ← pow_mul, ← pow_add, show K+K*4 = 5*K by omega, pow_succ]
  linarith only [mul_le_mul_of_nonneg_left hs' (pow_nonneg hs.le (5*K)), pow_nonneg hs.le (5*K)]

/-- Absorb a fixed exponential cost in the number of legs only after
choosing the target power. Here s is the square root of the small scale. -/
theorem polynomial (h : Second t C) (hs : 0 < s) (hs' : s ≤ 1/100)
    (hl : (6*C)^(t.legs.card+1) * s^b ≤ 1)
    (hk : b+R+3 ≤ K) (hm : K ≤ m+1)
    (hv : t.variation m ≤ s^(6*K))
    (ha : t.moment m s⁻¹ (6*K) ≤ (s⁻¹)^2)
    (hw : t.moment m s⁻¹ (4*m) ≤ (s⁻¹)^2) :
    |(∑ j ∈ range (m+1), t.term j) - t.prediction| ≤ (m+86 : ℝ) * s^R := by
  have hu : s ≤ 1 := hs'.trans (by norm_num)
  have hr := one_le_inv₀ hs |>.mpr hu
  have hc := h.one
  have hpos := zero_le_one.trans hc
  have hh : ((s⁻¹)⁻¹)^(m+1) ≤ s^K := by
    rw [inv_inv]
    exact pow_le_pow_of_le_one hs.le hu hm
  have hsmall : s^K ≤ 1/16 := by
    have h₁ := pow_le_pow_of_le_one hs.le hu (show 1 ≤ K by omega)
    rw [pow_one] at h₁
    exact h₁.trans (hs'.trans (by norm_num))
  have hδ : 84*s^K*s⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hs]
    have h₁ := pow_le_pow_of_le_one hs.le hu (show 2 ≤ K by omega)
    nlinarith only [h₁, mul_le_mul_of_nonneg_right hs' hs.le, hs.le]
  have h₀ := bound h hr hh hsmall hδ (pow_nonneg hs.le K) (inv_nonneg.mpr hs.le)
    (show 0 < 6*K by omega) (cutoff hs hs' (by omega) hv ha)
    (hw.trans (pow_le_pow_right₀ hr (by decide : 2 ≤ 4)))
  let L := (6*C)^(t.legs.card+1)
  have hl' : 0 ≤ L := by unfold L; positivity
  have h₁ : s^K * s⁻¹ * L ≤ s^R := by
    rw [← div_eq_mul_inv, div_mul_eq_mul_div, div_le_iff₀ hs, mul_comm (s^K)]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hs.le hu
      (show b+R+1 ≤ K by omega)) hl').trans ?_
    rw [pow_succ, pow_add, ← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (by positivity) hl) hs.le
  have h₂ : (s^K)^2 * C^t.legs.card ≤ s^R := by
    refine le_trans ?_ h₁
    have h₂' : C^t.legs.card ≤ L :=
      (pow_le_pow_right₀ hc (Nat.le_succ _)).trans
        (pow_le_pow_left₀ hpos (by linarith only [hc]) _)
    rw [sq]
    exact mul_le_mul (mul_le_mul_of_nonneg_left ((pow_le_one₀ hs.le hu).trans hr)
      (by positivity)) h₂' (by positivity) (by positivity)
  have h₃ : s^K * s⁻¹ * (2*C)^(t.legs.card+1) ≤ s^R :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : 0 ≤ 2*C)
      (show 2*C ≤ 6*C by linarith only [hc]) _) (by positivity)).trans h₁
  refine h₀.trans ?_
  have h₄ := mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ (m+1:ℝ))
  unfold L at h₁
  linarith only [h₁, h₂, h₄]

end Power
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Table
