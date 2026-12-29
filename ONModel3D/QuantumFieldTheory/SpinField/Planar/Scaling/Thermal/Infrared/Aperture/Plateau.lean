module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Weight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Reduce strict growth of the charge weight to flat intervals whose
outer radius times the mass tends to zero. The taper keeps every
fixed enlargement in the same mass window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture

open Filter
open scoped Topology InnerProductSpace

open StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open Thermal.Length
open NonGaussian.Qualification (amplitude)

variable {β D K A η C c : ℝ} {i j N : ℕ} {z : Site} {e : Site × Site}

variable {M : ℝ}

structure Plateau (b : ℕ → ℝ) (u : ℕ → ℕ) (H : ℝ) : Prop where
  band : ∀ n, b n ∈ Set.Icc (betaChi/2) betaChi
  limit : Tendsto b atTop (𝓝[≤] betaChi)
  large : Tendsto u atTop atTop
  short : Tendsto (fun n => (2:ℝ)^(u n) * m (b n)) atTop (𝓝 0)
  flat : ∀ k : ℕ, ∀ᶠ n in atTop, weight (b n) (u n) ≤ H * weight (b n) (u n-k)

def Step (D : ℝ) (k : ℕ) : Prop :=
  ∀ β ∈ Set.Icc (betaChi/2) betaChi, ∀ i : ℕ, (2:ℝ)^(i+k) * m β ≤ D →
    2 * weight β i ≤ weight β (i+k)

theorem taper (hM : 1 ≤ M) (h : Comparison D M) (hn : ¬ ∃ k > 0, Step D k) :
    ∃ b u, Plateau b u (2*M^2) := by
  unfold Step at hn
  push Not at hn
  choose b hb a hw hbad using fun n : ℕ => hn (2*(n+1)) (by omega)
  let u (n : ℕ) := a n + (n+1)
  have ho (n : ℕ) : b n ∈ Set.Ioc 0 betaChi := in_band (hb n)
  have hu : Tendsto u atTop atTop := tendsto_atTop_mono
    (show ∀ n, n ≤ u n by intro n; unfold u; omega) tendsto_id
  have hm (n : ℕ) : (2:ℝ)^(u n) * m (b n) ≤ D :=
    dyadic_mono (ho n) (by unfold u; omega) (hw n)
  have ht : Tendsto b atTop (𝓝[≤] betaChi) := by
    refine tendsto_betaChi (D := D) ho
      ((tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < 2)).comp hu) fun n => ?_
    simpa only [Function.comp_apply,Nat.cast_pow,Nat.cast_two] using hm n
  refine ⟨b,u,hb,ht,hu,?_,?_⟩
  · have hp : Tendsto (fun n : ℕ => (2:ℝ)^(n+1)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_add_atTop_nat 1)
    refine squeeze_zero (fun n => mul_nonneg (by positivity) (m_nonneg (ho n)))
      (fun n => ?_) (hp.const_div_atTop D)
    rw [le_div_iff₀ (by positivity),mul_right_comm,← pow_add,
      show u n + (n+1) = a n + 2*(n+1) by unfold u; omega]
    exact hw n
  intro k
  filter_upwards [eventually_ge_atTop k] with n hkn
  have hp := zero_le_one.trans hM
  have hr := h _ (hb n) (a n) (u n-k) (by unfold u; omega)
    (dyadic_mono (ho n) (Nat.sub_le ..) (hm n))
  exact (h _ (hb n) (u n) _ (by unfold u; omega) (hw n)).trans
    ((mul_le_mul_of_nonneg_left ((hbad n).le.trans
      (mul_le_mul_of_nonneg_left hr zero_le_two)) hp).trans_eq (by ring))

theorem Step.logarithm {k : ℕ} (hs : Step D k) (hk : 0 < k)
    (hM : 1 ≤ M) (h : Comparison D M) (hb : β ∈ Set.Icc (betaChi/2) betaChi)
    (hij : i ≤ j) (hw : (2:ℝ)^j * m β ≤ D) :
    (j-i:ℝ) / k ≤ Real.logb 2 (weight β j) - Real.logb 2 (weight β i) +
      (1 + Real.logb 2 M) := by
  have hβ := in_band hb
  have hp : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have hm : 0 < M := zero_lt_one.trans_le hM
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases le_or_gt (i+k) j with ha|ha
    · have hh := hs β hb (j-k) (by rwa [Nat.sub_add_cancel (by omega)])
      rw [Nat.sub_add_cancel (by omega)] at hh
      have hb' := Real.logb_le_logb_of_le one_lt_two
        (mul_pos two_pos (weight_pos hβ.1 _)) hh
      rw [Real.logb_mul two_ne_zero (weight_pos hβ.1 _).ne', Real.logb_self_eq_one one_lt_two] at hb'
      have ht := ih (j-k) (by omega) (by omega) (dyadic_mono hβ (Nat.sub_le ..) hw)
      rw [Nat.cast_sub (by omega),sub_div,sub_div,div_self hp.ne'] at ht
      rw [sub_div]
      linarith only [ht,hb']
    have ht := Real.logb_le_logb_of_le one_lt_two (weight_pos hβ.1 i) (h β hb i j hij hw)
    rw [Real.logb_mul hm.ne' (weight_pos hβ.1 j).ne'] at ht
    have hi : (j:ℝ) - i ≤ k := sub_le_iff_le_add'.mpr
      (Nat.cast_le.mpr ha.le |>.trans_eq (Nat.cast_add i k))
    linarith only [ht,(div_le_one hp).mpr hi]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture
end
