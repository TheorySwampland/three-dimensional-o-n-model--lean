module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Scaled
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sum the geometric interpolation bounds down to an arbitrary lower cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Expansion

open Real Set

variable {κ p C B D K l b : ℝ} {f u : ℝ → ℝ} {g : ℝ → ℝ → ℝ}

private theorem envelope (hp : 0 < p) (hK : 0 ≤ K) (hb : 0 < b)
    (hl : b/2 ≤ l) (he : Series (K*l^(-p)) f) (hu : Series (K*b^(-p)) u) :
    Series (((2*2^p)*K)*b^(-p)) (fun t => f t-u t) := by
  have hd : (b/2)^(-p) = 2^p*b^(-p) := by
    rw [Real.div_rpow hb.le (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
      div_inv_eq_mul,mul_comm]
  refine (he.sub hu).mono ((add_le_add
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity : 0 < b/2)
      hl (neg_nonpos.mpr hp.le)) hK)
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity : 0 < b/2)
      (half_le_self hb.le) (neg_nonpos.mpr hp.le)) hK)).trans_eq ?_)
  rw [hd]
  ring

private theorem compare (hκ : 0 < κ) (hp : 0 < p) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {l b K : ℝ} {f u : ℝ → ℝ}, 0 < b → b ≤ 1 → 0 ≤ K →
      b/2 ≤ l → Series (K*l^(-p)) f → Series (K*b^(-p)) u →
      (∀ t : ℝ, |t| ≤ 1/2 → |f t-u t| ≤ 2*K*b^κ) →
      Estimate (A*K*b^(κ/2)) (fun t => f t-u t) := by
  obtain ⟨A,hA,ha⟩ := scaled hκ p
  have h₂ : 1 ≤ (2:ℝ)^p := Real.one_le_rpow (by norm_num) hp.le
  refine ⟨A*(2*2^p),one_le_mul_of_one_le_of_one_le hA (by linarith only [h₂]),?_⟩
  intro l b K f u hb hl hK hm hf hu he
  rw [mul_assoc A]
  refine ha hb hl (by positivity) (envelope hp hK hb hm hf hu) fun t ht => (he t ht).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by linarith only [h₂] : (2:ℝ) ≤ 2*2^p) hK) (by positivity)

private theorem series_zero (hK : 0 ≤ K) : Series K (fun _ => 0) :=
  ⟨fun _ => 0,fun _ => by simpa using hK,fun _ _ => by
    simp⟩

theorem dyadic (hκ : 0 < κ) (hp : 0 < p) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {l b K : ℝ} {f : ℝ → ℝ} {g : ℝ → ℝ → ℝ},
      0 < l → l ≤ b → b ≤ 1 → 1 ≤ K →
      (∀ r ∈ Icc l b, Series (K*r^(-p)) (g r)) → Series (K*l^(-p)) f →
      (∀ r ∈ Icc l b, ∀ t : ℝ, |t| ≤ 1/2 → |g r t-f t| ≤ K*r^κ) →
      (∀ t : ℝ, |t| ≤ 1/2 → |f t| ≤ K*b^κ) →
      |deriv f 0| ≤ C*K*b^(κ/2) ∧
        ∀ t : ℝ, |t| ≤ 1/2 → |f t - f 0 - deriv f 0*t| ≤ C*K*b^(κ/2)*t^2 := by
  obtain ⟨A,hA,ha⟩ := compare hκ hp
  let q := ((2:ℝ)^(κ/2))⁻¹
  have hq : 0 < q := by unfold q; positivity
  have hq' : q < 1 := inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by positivity))
  let D := A/(1-q)
  have hD : 0 < D := div_pos (zero_lt_one.trans_le hA) (sub_pos.mpr hq')
  have he : D*q + A = D := by
    have hm := div_mul_cancel₀ A (sub_pos.mpr hq').ne'
    unfold D
    linarith only [hm]
  have hAD : A ≤ D := by linarith only [he,mul_pos hD hq]
  refine ⟨D+A,by linarith only [hD,hA],?_⟩
  intro l b K f g hl hlb hu hk hs hf ht h₀
  have hK := zero_lt_one.trans_le hk
  have hb := hl.trans_le hlb
  have hh : ∀ m : ℕ, ∀ r ∈ Icc l b, r ≤ 2^m*l →
      Estimate (D*K*r^(κ/2)) (fun t => f t-g r t) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro r hr hm
      have hr' := hl.trans_le hr.1
      have hy := hr.2.trans hu
      by_cases hc : r/2 ≤ l
      · refine (ha hr' hy hK.le hc hf (hs r hr) ?_).mono ?_
        · intro t hh
          rw [abs_sub_comm]
          linarith only [ht r hr t hh,show 0 ≤ K*r^κ by positivity]
        · gcongr

      have hmid : r/2 ∈ Icc l b := ⟨(lt_of_not_ge hc).le,(half_le_self hr'.le).trans hr.2⟩
      have hd : Estimate (A*K*r^(κ/2)) (fun t => g (r/2) t-g r t) := by
        refine ha hr' hy hK.le le_rfl (hs _ hmid) (hs _ hr) fun t h => ?_
        have hy' := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (half_pos hr').le
          (half_le_self hr'.le) hκ.le) hK.le
        have h₁ := abs_sub_le (g (r/2) t) (f t) (g r t)
        rw [abs_sub_comm (f t)] at h₁
        linarith only [h₁,hy',ht _ hmid t h,ht _ hr t h]
      cases m with
      | zero => simp only [pow_zero,one_mul] at hm; exact (hc ((half_le_self hr'.le).trans hm)).elim
      | succ n =>
        rw [pow_succ] at hm
        have hr₁ := ih n (Nat.lt_succ_self _) _ hmid (by linarith only [hm])
        have h₁ := hr₁.add hd (hf.sub (hs _ hmid)).differentiableAt
          ((hs _ hmid).sub (hs _ hr)).differentiableAt
        rw [show D*K*(r/2)^(κ/2)+A*K*r^(κ/2) = D*K*r^(κ/2) by
          rw [Real.div_rpow hr'.le (by norm_num),div_eq_mul_inv]
          change D*K*(r^(κ/2)*q)+A*K*r^(κ/2) = _
          linear_combination K*r^(κ/2)*he] at h₁
        simpa only [sub_add_sub_cancel] using h₁
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (b/l) (by norm_num : (1:ℝ) < 2)
  have hh' := hh m b (right_mem_Icc.mpr hlb) ((div_lt_iff₀ hl).mp hm).le
  have hg := hs b (right_mem_Icc.mpr hlb)
  have hh₀ : Estimate (A*K*b^(κ/2)) (g b) := by
    have he' := ha hb hu hK.le (half_le_self hb.le) hg
      (series_zero (by positivity)) (by
        intro t h
        rw [sub_zero]
        have hv := abs_add_le (g b t - f t) (f t)
        rw [sub_add_cancel] at hv
        linarith only [hv,ht b (right_mem_Icc.mpr hlb) t h,h₀ t h])
    simpa only [sub_zero] using he'
  have hw := hh'.add hh₀ (hf.sub hg).differentiableAt hg.differentiableAt
  simp only [sub_add_cancel,← add_mul] at hw
  exact hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Expansion
end
