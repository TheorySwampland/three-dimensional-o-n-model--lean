module

import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Advance.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Fixed.Advance.Short
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Bound.Round
import Mathlib.Tactic.Linarith

/-! The central cut and a finite polygon with priced arcs control the
signed impulse by the physical budget. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Fixed.Advance

open Equator Equator.Loop Equator.Loop.Time Equator.Loop.Time.Fixed
open Equator.Quiet

open Filter Set Real MeasureTheory StatisticalMechanics
open UniqueCFT.Geometry (Observed)
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.ArcLoop
open Loop Loop.Probe Loop.Time

variable {ρ : ProbabilityMeasure ℝ} {T p x a : ℝ}

theorem fixed_of_value (hIn : Surface.Drift.Input)
    (hρ : ∀ᵐ κ ∂ρ.toMeasure, κ ∈ Ioo (1:ℝ) 2) (hT : 0 < T)
    (hp : 0 < p) (hx : exp x ≤ 1/16) (ha : a ∈ Ioc 0 (π/2)) (n : ℕ)
    (hv : ∀ j : ℕ, 0 < j → ∃ D : ℝ, ∀ τ : Length.Band, ∀ R r, 0 < r → r < R → R < 2*r →
      -D ≤ Lattice.value (Surface.entropy τ) R r j) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ τ : Length.Band, ∀ s,
      |test ρ T n s (fun R r => impulse (Surface.entropy τ) R r - central (Surface.entropy τ) R r a)| ≤
        K*(1+∫ u in (0:ℝ)..T, Equator.Loop.Time.Fixed.budget (Surface.entropy τ) p x (s+u)) := by
  have hρ' : ∀ᵐ κ ∂ρ.toMeasure, κ ∈ Ioo (1/2:ℝ) 2 :=
    hρ.mono fun _ h => ⟨lt_trans (by norm_num) h.1,h.2⟩
  have ha' : a ∈ Icc 0 (π/2) := ⟨ha.1.le,ha.2⟩
  obtain ⟨j,B,hB,hshort⟩ := short_price hIn hρ hT hp hx ha
  obtain ⟨D,hD⟩ := hv (j+5) (by omega)
  obtain ⟨C,d,hd⟩ := Surface.Drift.Bound.round hIn
  let D₀ := max D 0
  let E := max (2*separatorBound siteBound C d) 0
  let m := Ratio.mass T n
  have hm : 0 ≤ m := intervalIntegral.integral_nonneg hT.le
    (fun u _ => (Potential.cutoff_range T n u).1)
  have hD₀ : 0 ≤ D₀ := le_max_right _ _
  have hE : 0 ≤ E := le_max_right _ _
  have hconst (c : ℝ) : mean ρ T n (fun _ => c) = m*c := by
    rw [mean,integral_mul_const,product,integral_fun_fst (Potential.cutoff T n),
      probReal_univ,one_smul,← intervalIntegral.integral_of_le hT.le]
    rfl
  refine ⟨m*(D₀+E)+B,add_nonneg (mul_nonneg hm (add_nonneg hD₀ hE)) hB,?_⟩
  intro τ s
  let S := Surface.entropy τ
  have hs := Surface.strip τ
  have he := (Surface.partition τ).exterior
  let I := ∫ u in (0:ℝ)..T, Equator.Loop.Time.Fixed.budget S p x (s+u)
  have hI : 0 ≤ I := intervalIntegral.integral_nonneg hT.le
    (fun u _ => zero_le_one.trans (Surface.Fixed.budget_one hIn τ hp hx (s+u)))
  have hband : ∀ᵐ z ∂product ρ T, scale s z < inner s z ∧ inner s z < 2*scale s z := by
    filter_upwards [supports hρ T] with z hz
    have hr : 0 < scale s z := exp_pos _
    exact ⟨by simpa only [one_mul,Probe.inner] using mul_lt_mul_of_pos_right hz.2.1 hr,
      mul_lt_mul_of_pos_right hz.2.2 hr⟩
  have hR := observed_inner hρ' T s
  have hr := observed_scale ρ T s
  have himp := impulse_observed S hR hr
  have hcent := central_observed hs hR hr ha.2
  have hsplit :
      test ρ T n s (fun R r => impulse S R r - central S R r a) =
        test ρ T n s (impulse S) - test ρ T n s (fun R r => central S R r a) :=
    mean_sub himp hcent n
  have hval :
      -(m*D₀) ≤ test ρ T n s (fun R r => Lattice.value S R r (j+5)) := by
    have hl := mean_mono (Observed.const _ (-D₀)) (value_observed S hR hr (j+5))
      (hband.mono fun z hz => (neg_le_neg (le_max_left D 0)).trans
        (hD τ (inner s z) (scale s z) (exp_pos _) hz.1 hz.2)) n
    rw [hconst,mul_neg] at hl
    exact hl
  have hlo :
      -(m*D₀) - B*(1+I) ≤ test ρ T n s (fun R r => impulse S R r - central S R r a) := by
    rw [hsplit]
    have hcmp := (test_compare hs hρ' T n s ha' j).1
    have hnet := test_identity S hρ' T n s j
    have hpay : test ρ T n s (fun R r => omitted S R r a j) ≤ B*(1+I) := hshort τ s n
    linarith only [hval,hcmp,hnet,hpay]
  have hup : test ρ T n s (fun R r => impulse S R r - central S R r a) ≤ m*E := by
    rw [← hconst]
    refine mean_mono (himp.sub hcent) (Observed.const _ E) ?_ n
    filter_upwards [gap hρ' T s,hband] with z hz hz'
    have hRpos := hz.pos.trans hz'.1
    have hl := hz'.1.le.trans (le_mul_of_one_le_left hRpos.le (by norm_num : (1:ℝ) ≤ 2))
    exact ((sub_le_self _ (central_nonneg hs hz ha')).trans
      (impulse_upper hs he (hd τ) hz hRpos hl hz'.2.le)).trans (le_max_left _ _)
  have hscale : m*(D₀+E) ≤ m*(D₀+E)*(1+I) :=
    le_mul_of_one_le_right (mul_nonneg hm (add_nonneg hD₀ hE)) (le_add_of_nonneg_right hI)
  apply abs_le.mpr
  exact ⟨by nlinarith only [hlo,hscale,mul_nonneg hm hE],
    by nlinarith only [hup,hscale,mul_nonneg hm hD₀,mul_nonneg hB (add_nonneg zero_le_one hI)]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Fixed.Advance
end
