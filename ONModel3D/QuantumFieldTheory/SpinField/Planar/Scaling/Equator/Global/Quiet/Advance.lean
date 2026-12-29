module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Matching
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Only finitely many changes of aperture are used after the cut has been fixed.
The index of the last change can depend on the cut. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet

open Set Real Filter
open scoped Topology

theorem advance {P : ℝ → ℕ → ℝ} {W : ℝ → ℝ → ℕ → ℝ} {v : ℕ → ℝ} {C α : ℝ}
    (hC : 0 ≤ C) (hα : 0 < α)
    (h₁ : ∀ᶠ w in 𝓝[>] (0:ℝ), ∃ D : ℝ, ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ᶠ i in atTop,
      |P a i - W w a i| ≤ D*a)
    (hs : ∀ᶠ w in 𝓝[>] (0:ℝ), ∀ a ∈ Ioc 0 (w/2), ∀ᶠ i in atTop,
      |W (2*w) a i - W w a i| ≤ C*w^α)
    (he : ∀ᶠ w in 𝓝[>] (0:ℝ), ∀ a ∈ Icc (w/4) (w/2), ∀ᶠ i in atTop,
      |W w a i - v i| ≤ C*w^α) : Aligned P v := by
  let K := C / (1-(1/2:ℝ)^α)
  have hc : 0 < 1-(1/2:ℝ)^α :=
    sub_pos.mpr (rpow_lt_one (by norm_num) (by norm_num) hα)
  have hk : K * (1-(1/2:ℝ)^α) = C := div_mul_cancel₀ _ hc.ne'
  have hK : C ≤ K := le_div_iff₀ hc |>.mpr
    (mul_le_of_le_one_right hC (sub_le_self _ (by positivity)))
  obtain ⟨δ,hδ,hgood⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (hs.and he)
  have finite (k : ℕ) (w : ℝ) (hw : w ∈ Ioc 0 δ) (a : ℝ) (ha : a ∈ Ioc 0 (w/2))
      (ht : w/4 * (1/2:ℝ)^k ≤ a) :
      ∀ᶠ i in atTop, |W w a i - v i| ≤ K*w^α := by
    induction k generalizing w with
    | zero =>
      rw [pow_zero,mul_one] at ht
      filter_upwards [(hgood hw).2 a ⟨ht,ha.2⟩] with i hi
      exact hi.trans (mul_le_mul_of_nonneg_right hK (rpow_nonneg hw.1.le _))
    | succ k ih =>
      by_cases h : w/4 ≤ a
      · filter_upwards [(hgood hw).2 a ⟨h,ha.2⟩] with i hi
        exact hi.trans (mul_le_mul_of_nonneg_right hK (rpow_nonneg hw.1.le _))
      have hw' : w/2 ∈ Ioc 0 δ := ⟨half_pos hw.1,(half_le_self hw.1.le).trans hw.2⟩
      have ha' : a ∈ Ioc 0 (w/2/2) := ⟨ha.1,by linarith only [h]⟩
      have ht' : w/2/4 * (1/2:ℝ)^k ≤ a := by
        rw [pow_succ] at ht
        linarith only [ht]
      filter_upwards [(hgood hw').1 a ha',ih _ hw' ha' ht'] with i hi hj
      rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hi
      refine (abs_sub_le _ (W (w/2) a i) _).trans ((add_le_add hi hj).trans ?_)
      rw [show w/2 = w*(1/2) by ring, mul_rpow hw.1.le (by norm_num : (0:ℝ) ≤ 1/2)]
      have hq := rpow_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hα
      rw [← add_mul,mul_comm (w^α),← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (rpow_nonneg hw.1.le _)
      linarith only [hk,mul_le_of_le_one_right hC hq.le]
  intro ε hε
  have ht := ((Real.continuousAt_rpow_const 0 α (.inr hα.le)).tendsto.const_mul K)
  rw [Real.zero_rpow hα.ne',mul_zero] at ht
  obtain ⟨w,⟨D,hd⟩,hw,hsmall⟩ := (h₁.and ((show ∀ᶠ w in 𝓝[>] (0:ℝ), w ∈ Ioc 0 δ from
    Ioc_mem_nhdsGT hδ).and ((ht.mono_left nhdsWithin_le_nhds).eventually_lt_const
      (half_pos hε)))).exists
  have hz : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hd' := hz.const_mul D
  rw [mul_zero] at hd'
  filter_upwards [hd,hd'.eventually_lt_const (half_pos hε),Ioc_mem_nhdsGT (half_pos hw.1)]
    with a ha hd'' ha'
  have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).const_mul (w/4)
  rw [mul_zero] at hp
  obtain ⟨k,hk'⟩ := (hp.eventually_lt_const ha'.1).exists
  filter_upwards [ha, finite k w hw a ha' hk'.le] with i hi hj
  exact (abs_sub_le _ (W w a i) _).trans_lt
    ((add_lt_add (hi.trans_lt hd'') (hj.trans_lt hsmall)).trans_eq (add_halves ε))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet
end
