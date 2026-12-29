module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Advance.Align
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Recovery.Allowance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Consecutive terminal bands have a common endpoint. An exponential
error in their index gives the required power error in the aperture. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Change

open Filter Set Real MeasureTheory StatisticalMechanics
open scoped Topology
open Window (aperture aperture_succ)
open NonGaussian (betaChi)
open Plane (entropy)
open Loop Loop.Probe

def lastFraction : ℝ := 1/(32*exp 16)

private theorem lastFraction_pos : 0 < lastFraction :=
  div_pos one_pos (mul_pos (by norm_num) (exp_pos _))

private theorem last_boundary (z : ℝ) (j : ℕ) :
    exp (aperture z (j+1))/32 = lastFraction * exp (aperture z j) := by
  rw [aperture_succ,exp_sub,div_div,mul_comm (exp (16:ℝ)),lastFraction,one_div,inv_mul_eq_div]

private theorem last_cover {z w : ℝ} {J : ℕ}
    (hw : w ∈ Ioc 0 (exp (aperture z J)/32)) :
    ∃ j ≥ J, w ∈ Icc (lastFraction*exp (aperture z j)) (exp (aperture z j)/32) := by
  let f (j : ℕ) := exp (aperture z j)/32
  have ht : Tendsto (fun j : ℕ => f (j+1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,zero_div] using
      ((Loop.Time.Recovery.aperture_tendsto z).div_const 32).comp (tendsto_add_atTop_nat 1)
  have he : ∃ j : ℕ, J ≤ j ∧ f (j+1) ≤ w :=
    ((eventually_ge_atTop J).and (ht.eventually_le_const hw.1)).exists
  let j := Nat.find he
  have hj : J ≤ j ∧ f (j+1) ≤ w := Nat.find_spec he
  refine ⟨j,hj.1,?_⟩
  refine ⟨(last_boundary z j).symm.le.trans hj.2,?_⟩
  by_cases h : j = J
  · rw [h]
    exact hw.2
  by_contra! hu
  have hp : 1 ≤ j := by omega
  exact Nat.find_min he (Nat.sub_lt hp zero_lt_one)
    ⟨by omega,by rw [Nat.sub_add_cancel hp]; exact hu.le⟩

theorem of_last {P : ℝ → ℝ → ℕ → ℝ} {z γ : ℝ} (hγ : 0 < γ)
    (h : ∃ C ≥ (0:ℝ), ∀ᶠ j in atTop,
      ∀ w ∈ Icc (lastFraction*exp (aperture z j)) (exp (aperture z j)/32),
      ∀ a ∈ Icc (w/4) (w/2), ∀ᶠ i in atTop, P w a i ≤ C*exp (-(γ/3)*j)) :
    ∃ D ≥ (0:ℝ), ∀ᶠ w in 𝓝[>] (0:ℝ),
      ∀ a ∈ Icc (w/4) (w/2), ∀ᶠ i in atTop, P w a i ≤ D*w^(γ/48) := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨J,hJ⟩ := eventually_atTop.mp h
  let δ := lastFraction*exp z
  have hδ : 0 < δ := mul_pos lastFraction_pos (exp_pos _)
  let D := C/δ^(γ/48)
  have hD : 0 ≤ D := div_nonneg hC (rpow_nonneg hδ.le _)
  have hpow (j : ℕ) :
      (lastFraction*exp (aperture z j))^(γ/48) = δ^(γ/48)*exp (-(γ/3)*j) := by
    rw [aperture,sub_eq_add_neg,exp_add,← mul_assoc,
      mul_rpow hδ.le (exp_pos _).le,rpow_def_of_pos (exp_pos (-(16*(j:ℝ)))),log_exp]
    congr 2
    ring
  refine ⟨D,hD,?_⟩
  filter_upwards [Ioc_mem_nhdsGT (div_pos (exp_pos (aperture z J)) (by norm_num : (0:ℝ) < 32))]
    with w hw a ha
  obtain ⟨j,hj,hband⟩ := last_cover hw
  filter_upwards [hJ j hj w hband a ha] with i hi
  calc
    P w a i ≤ C*exp (-(γ/3)*j) := hi
    _ = D*(lastFraction*exp (aperture z j))^(γ/48) := by
      change C*exp (-(γ/3)*j) = (C/δ^(γ/48))*(lastFraction*exp (aperture z j))^(γ/48)
      rw [hpow,← mul_assoc,div_mul_cancel₀ _ (rpow_pos_of_pos hδ _).ne']
    _ ≤ D*w^(γ/48) := mul_le_mul_of_nonneg_left
      (rpow_le_rpow (mul_pos lastFraction_pos (exp_pos _)).le hband.1 (by linarith only [hγ])) hD

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ × ℝ → ℝ} {T : ℝ}

theorem align_of_last (hν : IsFreeBoundaryState betaChi ν) (hη : Weight η)
    (hn : 0 ≤ η) (hs : tsupport η ⊆ patch) (hT : 0 ≤ T)
    (t : ℕ → ℝ) (n : ℕ) {z γ q : ℝ} (hγ : 0 < γ)
    (hterminal :
      let ρ := distribution hη hn
      ∃ C ≥ (0:ℝ), ∀ᶠ j in atTop,
        ∀ w ∈ Icc (lastFraction*exp (aperture z j)) (exp (aperture z j)/32),
        ∀ a ∈ Icc (w/4) (w/2), ∀ᶠ i in atTop,
          |middle (entropy ν) ρ T n t 0 i + caps (entropy ν) ρ T n (t i) w a -
              value (entropy ν) ρ T n (t i) w| ≤ C*exp (-(γ/3)*j) ∧
          |value (entropy ν) ρ T n (t i) w - Ratio.mass T n * (2*q)| ≤ C*exp (-(γ/3)*j)) :
    Aligned (middle (entropy ν) (distribution hη hn) T n t)
      (fun _ => Ratio.mass T n * (2*q)) := by
  let ρ := distribution hη hn
  let P (w a : ℝ) (i : ℕ) :=
    max |middle (entropy ν) ρ T n t 0 i + caps (entropy ν) ρ T n (t i) w a -
        value (entropy ν) ρ T n (t i) w|
      |value (entropy ν) ρ T n (t i) w - Ratio.mass T n * (2*q)|
  have h : ∃ C ≥ (0:ℝ), ∀ᶠ j in atTop,
      ∀ w ∈ Icc (lastFraction*exp (aperture z j)) (exp (aperture z j)/32),
      ∀ a ∈ Icc (w/4) (w/2), ∀ᶠ i in atTop, P w a i ≤ C*exp (-(γ/3)*j) := by
    obtain ⟨C,hC,h⟩ := hterminal
    refine ⟨C,hC,?_⟩
    filter_upwards [h] with j hj w hw a ha
    filter_upwards [hj w hw a ha] with i hi
    exact max_le hi.1 hi.2
  obtain ⟨D,hD,hgood⟩ := of_last hγ h
  refine align hν hη hn hs hT t n hD (show 0 < γ/48 from div_pos hγ (by norm_num)) ?_
  filter_upwards [hgood] with w hw a ha
  filter_upwards [hw a ha] with i hi
  exact ⟨(le_max_left _ _).trans hi,(le_max_right _ _).trans hi⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Change
end
