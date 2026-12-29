module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment.Bounded
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A first-moment bound on the middle factor interpolates with
the three high moments, without changing the scales of the outer roots. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Root

open MeasureTheory
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment (Bounded)

private theorem factor_le {x y z q : ℝ} {n : ℕ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hq : 0 ≤ q) (hn : 2*q+1 ≤ (n:ℝ)) :
    x^q * y^q * z ≤ 1 + x^n + y^n + z^n := by
  let T := max 1 (max x (max y z))
  have hT : 1 ≤ T := le_max_left ..
  have hT₀ := zero_le_one.trans hT
  have hxT : x ≤ T := (le_max_left x (max y z)).trans (le_max_right ..)
  have hyT : y ≤ T := (le_max_left y z).trans ((le_max_right x (max y z)).trans (le_max_right ..))
  have hzT : z ≤ T := (le_max_right y z).trans ((le_max_right x (max y z)).trans (le_max_right ..))
  calc
    _ ≤ T^q * T^q * T := mul_le_mul
      (mul_le_mul (Real.rpow_le_rpow hx hxT hq) (Real.rpow_le_rpow hy hyT hq)
        (Real.rpow_nonneg hy _) (Real.rpow_nonneg hT₀ _))
      hzT hz (mul_nonneg (Real.rpow_nonneg hT₀ _) (Real.rpow_nonneg hT₀ _))
    _ = T^(2*q+1) := by
      rw [show 2*q+1 = q+q+1 by ring, Real.rpow_add (zero_lt_one.trans_le hT),
        Real.rpow_add (zero_lt_one.trans_le hT), Real.rpow_one]
    _ ≤ T^n := by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hT hn
    _ ≤ _ := by
      unfold T
      rw [max_pow_of_nonneg zero_le_one (hx.trans (le_max_left ..)),
        max_pow_of_nonneg hx (hy.trans (le_max_left ..)), max_pow_of_nonneg hy hz, one_pow]
      refine max_le ?_ (max_le ?_ (max_le ?_ ?_))
      all_goals linarith only [pow_nonneg hx n, pow_nonneg hy n, pow_nonneg hz n]

variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

private theorem bounded_rpow {f : Ω → ℝ} (hf : Bounded f) (h0 : ∀ x, 0 ≤ f x)
    {p : ℝ} (hp : 0 ≤ p) : Bounded fun x => f x ^ p := by
  obtain ⟨C,hC⟩ := hf.bound
  refine ⟨(Real.continuous_rpow_const hp).measurable.comp hf.meas, (max 0 C)^p, fun x => ?_⟩
  rw [abs_of_nonneg (Real.rpow_nonneg (h0 x) _)]
  exact Real.rpow_le_rpow (h0 x) ((le_abs_self _).trans ((hC x).trans (le_max_right ..))) hp

private theorem memLp_bounded {f : Ω → ℝ} (hf : Bounded f) (p : ENNReal) : MemLp f p μ := by
  obtain ⟨C,hC⟩ := hf.bound
  exact MemLp.of_bound hf.meas.aestronglyMeasurable C
    (.of_forall fun x => (Real.norm_eq_abs _).le.trans (hC x))

private theorem triple_unit {a b c : Ω → ℝ} (ha : Bounded a) (hb : Bounded b) (hc : Bounded c)
    (ha₀ : ∀ x, 0 ≤ a x) (hb₀ : ∀ x, 0 ≤ b x) (hc₀ : ∀ x, 0 ≤ c x)
    {n : ℕ} {β : ℝ} (hβ : 0 < β) (hβ' : β < 1) (hn : 2/(1-β)+1 ≤ (n:ℝ))
    (hA : (∫ x, a x ^ n ∂μ) ≤ 1) (hB : (∫ x, b x ^ n ∂μ) ≤ 1)
    (hC : (∫ x, c x ^ n ∂μ) ≤ 1) :
    ∫ x, a x * c x * b x ∂μ ≤ 4 * (∫ x, c x ∂μ)^β := by
  let p := 1/β
  let q := 1/(1-β)
  have he : 0 < 1-β := sub_pos.mpr hβ'
  have hq : 0 < q := one_div_pos.mpr he
  have hpq : Real.HolderConjugate p q := Real.holderConjugate_iff.mpr
    ⟨by unfold p; rw [one_div, one_lt_inv₀ hβ]; exact hβ',
      by simp [p,q]⟩
  let f (x : Ω) := c x ^ β
  let g (x : Ω) := a x * b x * c x ^ (1-β)
  have hf : Bounded f := bounded_rpow hc hc₀ hβ.le
  have hg : Bounded g := (ha.mul hb).mul (bounded_rpow hc hc₀ he.le)
  have hf₀ (x : Ω) : 0 ≤ f x := Real.rpow_nonneg (hc₀ x) _
  have hg₀ (x : Ω) : 0 ≤ g x :=
    mul_nonneg (mul_nonneg (ha₀ x) (hb₀ x)) (Real.rpow_nonneg (hc₀ x) _)
  have hf_eq (x : Ω) : f x ^ p = c x := by
    change (c x ^ β)^p = c x
    rw [← Real.rpow_mul (hc₀ x), show β*p = 1 by unfold p; field_simp, Real.rpow_one]
  have hg_eq (x : Ω) : g x ^ q = a x ^ q * b x ^ q * c x := by
    change (a x * b x * c x ^ (1-β))^q = _
    rw [Real.mul_rpow (mul_nonneg (ha₀ x) (hb₀ x)) (Real.rpow_nonneg (hc₀ x) _),
      Real.mul_rpow (ha₀ x) (hb₀ x), ← Real.rpow_mul (hc₀ x),
      show (1-β)*q = 1 by unfold q; field_simp, Real.rpow_one]
  have hg_int : (∫ x, g x ^ q ∂μ) ≤ 4 := by
    let h (x : Ω) := 1 + a x ^ n + b x ^ n + c x ^ n
    have h₁ : Bounded fun x => 1 + a x ^ n := (Bounded.const 1).add (ha.pow n)
    have h₂ := h₁.add (hb.pow n)
    have h₃ : Bounded h := h₂.add (hc.pow n)
    refine (integral_mono ((bounded_rpow hg hg₀ hq.le).integrable μ) (h₃.integrable μ)
      fun x => (hg_eq x).le.trans (factor_le (ha₀ x) (hb₀ x) (hc₀ x) hq.le
        (by unfold q; rw [mul_one_div]; exact hn))).trans ?_
    dsimp only [h]
    rw [integral_add (h₂.integrable μ) ((hc.pow n).integrable μ),
      integral_add (h₁.integrable μ) ((hb.pow n).integrable μ),
      integral_add ((Bounded.const 1).integrable μ) ((ha.pow n).integrable μ),
      integral_const, probReal_univ, one_smul]
    linarith only [hA,hB,hC]
  have hfg (x : Ω) : a x * c x * b x = f x * g x := by
    have hpow : c x ^ β * c x ^ (1-β) = c x := by
      rw [← Real.rpow_add' (hc₀ x) (show β+(1-β) ≠ 0 by ring_nf; norm_num),
        show β+(1-β) = 1 by ring, Real.rpow_one]
    calc
      _ = a x * b x * (c x ^ β * c x ^ (1-β)) := by rw [hpow]; ring
      _ = _ := by unfold f g; ring
  simp_rw [hfg]
  refine (integral_mul_le_Lp_mul_Lq_of_nonneg hpq (.of_forall hf₀) (.of_forall hg₀)
    (memLp_bounded μ hf _) (memLp_bounded μ hg _)).trans ?_
  simp_rw [hf_eq]
  have hq_inv : 1/q = 1-β := by simp [q]
  have hp_inv : 1/p = β := by simp [p]
  rw [hq_inv, hp_inv, mul_comm (4:ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (integral_nonneg hc₀) _)
  exact (Real.rpow_le_rpow (integral_nonneg fun x => Real.rpow_nonneg (hg₀ x) _) hg_int he.le).trans
    ((Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 4 by norm_num) (show 1-β ≤ 1 by linarith)).trans_eq
      (Real.rpow_one _))

theorem triple_moment {a b c : Ω → ℝ} (ha : Bounded a) (hb : Bounded b) (hc : Bounded c)
    {A B C m β : ℝ} {n : ℕ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hβ : 0 < β) (hβ' : β < 1) (hn : 2/(1-β)+1 ≤ (n:ℝ))
    (haN : (∫ x, |a x|^n ∂μ) ≤ A^n) (hbN : (∫ x, |b x|^n ∂μ) ≤ B^n)
    (hcN : (∫ x, |c x|^n ∂μ) ≤ C^n) (hm : (∫ x, |c x| ∂μ) ≤ m) :
    ∫ x, |a x| * |c x| * |b x| ∂μ ≤ 4*A*B*C^(1-β)*m^β := by
  let a' (x : Ω) := |a x| / A
  let b' (x : Ω) := |b x| / B
  let c' (x : Ω) := |c x| / C
  have normalize {f : Ω → ℝ} {D : ℝ} (hD : 0 < D) (h : (∫ x, |f x|^n ∂μ) ≤ D^n) :
      (∫ x, (|f x|/D)^n ∂μ) ≤ 1 := by
    simp_rw [div_pow]
    rw [integral_div]
    exact (div_le_one (pow_pos hD _)).mpr h
  have h := triple_unit μ (ha.abs.div_const A) (hb.abs.div_const B) (hc.abs.div_const C)
    (fun x => div_nonneg (abs_nonneg _) hA.le) (fun x => div_nonneg (abs_nonneg _) hB.le)
    (fun x => div_nonneg (abs_nonneg _) hC.le) hβ hβ' hn
    (normalize hA haN) (normalize hB hbN) (normalize hC hcN)
  change (∫ x, a' x * c' x * b' x ∂μ) ≤ 4 * (∫ x, c' x ∂μ)^β at h
  have hrew (x : Ω) : a' x * c' x * b' x = (|a x| * |c x| * |b x|)/(A*B*C) := by
    unfold a' b' c'
    ring
  simp_rw [hrew, integral_div, c'] at h
  rw [integral_div] at h
  have hABC := mul_pos (mul_pos hA hB) hC
  have hm₀ := (integral_nonneg fun x => abs_nonneg (c x)).trans hm
  calc
    _ ≤ 4 * ((∫ x, |c x| ∂μ)/C)^β * (A*B*C) := (div_le_iff₀ hABC).mp h
    _ ≤ 4 * (m/C)^β * (A*B*C) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (div_nonneg (integral_nonneg (fun x => abs_nonneg (c x))) hC.le)
          (div_le_div_of_nonneg_right hm hC.le) hβ.le) (by norm_num)) hABC.le
    _ = _ := by
      rw [Real.div_rpow hm₀ hC.le]
      have hpow : C^(1-β) * C^β = C := by
        rw [← Real.rpow_add hC, sub_add_cancel, Real.rpow_one]
      have he : C / C^β = C^(1-β) :=
        (div_eq_iff (Real.rpow_pos_of_pos hC β).ne').mpr hpow.symm
      calc
        _ = 4*A*B*(C/C^β)*m^β := by ring
        _ = _ := by rw [he]

theorem square_moment {c : Ω → ℝ} (hc : Bounded c) {C m β : ℝ} {n : ℕ} (hC : 0 < C)
    (hβ : 0 < β) (hβ' : β < 1) (hn : 2/(1-β)+1 ≤ (n:ℝ))
    (hcN : (∫ x, |c x|^n ∂μ) ≤ C^n) (hm : (∫ x, |c x| ∂μ) ≤ m) :
    ∫ x, (c x)^2 ∂μ ≤ 4*C^(2-β)*m^β := by
  have h := triple_moment μ hc (Bounded.const 1) hc hC zero_lt_one hC hβ hβ' hn
    hcN (by simp) hcN hm
  simp only [abs_one, mul_one, ← pow_two, sq_abs] at h
  refine h.trans_eq ?_
  rw [show 2-β = 1+(1-β) by ring, Real.rpow_add hC, Real.rpow_one, ← mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Root
end
