module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Ring.Plateau
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Integrate all annuli and remove the moving tail uniformly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Radial

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open Source.Motion
open Source.Gate (width width_pos)
open scoped Topology

variable {t s u h R q a b r L : ℝ} {x : Point 2}

open Critical NonGaussian Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_one cut_zero cut_smooth)
open Source.Lattice (Window probe active_gap)

namespace Data

variable {d : Data} {C K ε D : ℝ} {m : ℕ}

theorem bound :
    ∃ D > (0:ℝ), ∀ {d : Data}, d.Valid →
      ∀ {C K ε a : ℝ} {m}, 1 ≤ C → 1 ≤ K → 0 < ε → d.ready C K ε a m →
      |d.value| ≤ D*rate d.s C K a := by
  obtain ⟨H,hH,hh⟩ := shell_estimate
  have hp := sub_pos.mpr ratio_lt
  refine ⟨H/(1-ratio),div_pos hH hp,?_⟩
  intro d e C K ε a m hc hk hε hd
  have h := remainder e (mul_nonneg hH.le (rate_nonneg e.curve hc hk a))
    (hh e hc hk hε hd) 0
  simpa only [Finset.range_zero,Finset.sum_empty,sub_zero,pow_zero,mul_one,
    div_mul_eq_mul_div] using h

theorem stable {H : ℝ} (hH : 1 ≤ H) (N : ℕ) :
    ∀ᶠ n in atTop, ∀ d : Data, n ≤ d.n → 0 < d.s → Profile.span d.s ≤ H →
      ∑ j ∈ Finset.range N, d.shell j = ∑ j ∈ Finset.range N, (d.truncate n).shell j := by
  have hh : ∀ᶠ n in atTop, ∀ j ∈ Finset.range N, ∀ m ≥ n,
      ∀ d : Data, 0 < d.s → Profile.span d.s ≤ H →
        (d.truncate m).shell j = (d.truncate n).shell j :=
    (eventually_all_finset _).mpr fun j _ => stable_shell hH j
  filter_upwards [hh] with n hn
  intro d hd hs hl
  exact Finset.sum_congr rfl fun j hj => hn j hj _ hd d hs hl

theorem uniform {H η : ℝ} (hH : 1 ≤ H) (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ {d : Data}, d.Valid → n ≤ d.n → 0 ≤ n →
      Profile.span d.s ≤ H →
      ∀ {C K ε a : ℝ} {m}, 1 ≤ C → 1 ≤ K → 0 < ε → d.ready C K ε a m →
      |d.value - (d.truncate n).value| ≤ η*rate d.s C K a := by
  obtain ⟨D,hD,hd⟩ := shell_estimate
  have hp := sub_pos.mpr ratio_lt
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one ratio_pos.le ratio_lt
  obtain ⟨N,hN⟩ := (ht.eventually (gt_mem_nhds
    (show 0 < η*(1-ratio)/(2*D) by positivity))).exists
  filter_upwards [stable hH N] with n hn
  intro d e hm h₀ hl C K ε a m hc hk hε h
  have hh : (d.truncate n).upper ≤ d.upper :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hm)
      zero_le_two) (sqrt_nonneg _)
  have h' : (d.truncate n).ready C K ε a m := by
    intro R hr hb u x hx
    exact h R hr (hb.trans (mul_le_mul_of_nonneg_left hh (by norm_num))) u x hx
  have e' : (d.truncate n).Valid :=
    ⟨e.law,e.space,e.bounded,e.field,e.time,e.curve,h₀,e.positive,
      e.small.trans (exp_le_exp.mpr (neg_le_neg hm)),e.thin⟩
  let V := rate d.s C K a
  have hv : 0 ≤ V := rate_nonneg e.curve hc hk a
  have hi := remainder e (mul_nonneg hD.le hv) (hd e hc hk hε h) N
  have hj := remainder e' (mul_nonneg hD.le hv) (hd e' hc hk hε h') N
  rw [hn d hm e.curve hl] at hi
  change ratio^N < _ at hN
  rw [lt_div_iff₀ (by positivity)] at hN
  refine (abs_sub_le _ (∑ j ∈ Finset.range N, (d.truncate n).shell j) _).trans ?_
  rw [abs_sub_comm _ (d.truncate n).value]
  refine (add_le_add hi hj).trans ?_
  change D*V*ratio^N/(1-ratio)+_ ≤ η*V
  rw [← add_div,div_le_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_right hN.le hv]

end Data
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Radial
end
