module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm.Positive
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Bubble
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Square integrability at a common magnetic scale.
Only the strict relative power of the axial correlation is used.
The estimate for translated samples includes coinciding lattice sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant

open PhaseDiagram QuantumFieldTheory.SpinField NonGaussian Filter
open NonGaussian.Threshold (axial)
open Planar.Stress.Fixed.Construction.Displacement.Report.White (floor_geometry)

def AxialPower (β : ℝ) : Prop :=
  ∃ η C : ℝ, 0 < η ∧ 0 < C ∧ ∀ r R : ℕ, 1 ≤ r → r ≤ R →
    axial (XY.freeState β) r ≤ C * ((R : ℝ)/r)^(3/2-η) * axial (XY.freeState β) R

namespace Bubble

variable {β η C : ℝ} {r R : ℕ}

def scale (β : ℝ) (R : ℕ) : ℝ := (R : ℝ)^3 * axial (XY.freeState β) R ^ 2

def mass (β : ℝ) (R : ℕ) : ℝ := ∑ x ∈ box R, spinTwoPoint (XY.freeState β) x ^ 2

theorem scale_nonneg (β : ℝ) (R : ℕ) : 0 ≤ scale β R := by
  unfold scale
  positivity

private theorem contract (hg : AxialPower β) [IsBoundaryPhase β] :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ R : ℕ, K ≤ R → scale β (R/K) ≤ scale β R / 2 := by
  obtain ⟨η,C,hη,_,h⟩ := hg
  have ht := (tendsto_rpow_atTop (by positivity : 0 < 2*η)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨K,hK,hK'⟩ := ((eventually_ge_atTop 2).and
    (ht.eventually_ge_atTop (2*C^2))).exists
  change 2*C^2 ≤ (K:ℝ)^(2*η) at hK'
  refine ⟨K,hK,fun R hR => ?_⟩
  let r := R/K
  obtain ⟨hr,hle,hkr,_⟩ := floor_geometry hK hR
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hR' : 0 < (R:ℝ) := Nat.cast_pos.mpr (by omega)
  have hk : (K:ℝ) ≤ R / (r:ℝ) := (le_div_iff₀ hr').mpr (by exact_mod_cast hkr)
  have h₁ := hK'.trans (Real.rpow_le_rpow (Nat.cast_nonneg K) hk (by positivity : 0 ≤ 2*η))
  have h₂ := pow_le_pow_left₀
    (NonGaussian.Threshold.axial_nonneg (NonGaussian.Threshold.free_boundary (β := β)) r)
    (h r R hr hle.le) 2
  have he : (((R:ℝ)/r)^(3/2-η))^2 = ((R:ℝ)/r)^3 / ((R:ℝ)/r)^(2*η) := by
    rw [← Real.rpow_mul_natCast (by positivity), show (3/2-η)*((2:ℕ):ℝ)=3-2*η by
      push_cast; ring, Real.rpow_sub (by positivity), show (3:ℝ)=((3:ℕ):ℝ) by norm_num,
      Real.rpow_natCast]
  rw [mul_pow, mul_pow, he] at h₂
  have h₃ : C^2 / ((R:ℝ)/r)^(2*η) ≤ 1/2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
    exact h₁
  refine (mul_le_mul_of_nonneg_left h₂ (pow_nonneg hr'.le 3)).trans ?_
  calc
    _ = (C^2 / ((R:ℝ)/r)^(2*η)) * scale β R := by unfold scale; field_simp
    _ ≤ (1/2) * scale β R := mul_le_mul_of_nonneg_right h₃ (scale_nonneg ..)
    _ = _ := by ring

variable [IsBoundaryPhase β]

private theorem annulus (hr : 1 ≤ r) (hle : r ≤ R) {K : ℕ} (hk : R ≤ K * r) :
    mass β R ≤ mass β r + (3 * (K:ℝ))^3 * scale β r := by
  have hν := NonGaussian.Threshold.free_boundary (β := β)
  have hs := Critical.Cut.box_subset hle
  unfold mass
  rw [← Finset.sum_sdiff hs (f := fun x => spinTwoPoint (XY.freeState β) x ^ 2), add_comm]
  refine add_le_add_right ?_ _
  calc
    _ ≤ ∑ _ ∈ box R \ box r, axial (XY.freeState β) r ^ 2 := by
      refine Finset.sum_le_sum fun x hx => pow_le_pow_left₀
        (NonGaussian.Threshold.twoPoint_nonneg hν x)
        (NonGaussian.Threshold.twoPoint_le_axial_of_notMem hν (Finset.mem_sdiff.mp hx).2) 2
    _ ≤ ∑ _ ∈ box R, axial (XY.freeState β) r ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, scale, ← mul_assoc, ← mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [Pressure.box_card]
      exact_mod_cast Nat.pow_le_pow_left (show 2 * R + 1 ≤ 3 * K * r by
        rw [mul_assoc]; omega) 3

theorem bound (hg : AxialPower β) :
    ∃ D : ℝ, 0 < D ∧ ∀ R : ℕ, 1 ≤ R → mass β R ≤ D * scale β R := by
  obtain ⟨K,hK,hs⟩ := contract hg
  have hν := NonGaussian.Threshold.free_boundary (β := β)
  have hp : 0 < axial (XY.freeState β) K :=
    Bridge.Arm.spinTwoPoint_pos (NonGaussian.Threshold.beta_pos (β := β)) _
  let D := max ((3 * ((2*K : ℕ):ℝ))^3) (mass β K / axial (XY.freeState β) K ^ 2)
  have hD : 0 < D := lt_of_lt_of_le (by positivity) (le_max_left ..)
  refine ⟨D,hD,fun R hR => ?_⟩
  induction R using Nat.strong_induction_on with
  | ind R ih =>
    by_cases h : K ≤ R
    · obtain ⟨hr,hle,_,hk⟩ := floor_geometry hK h
      have ha := (annulus (β := β) hr hle.le hk).trans
        (add_le_add (ih _ hle hr) (mul_le_mul_of_nonneg_right
          (show _ ≤ D from le_max_left ..) (scale_nonneg ..)))
      exact ha.trans (by linarith only [mul_le_mul_of_nonneg_left (hs R h) hD.le])
    have hm : mass β R ≤ mass β K := Finset.sum_le_sum_of_subset_of_nonneg
      (Critical.Cut.box_subset (le_of_not_ge h)) fun _ _ _ => sq_nonneg _
    have hs' : axial (XY.freeState β) K ^ 2 ≤ scale β R :=
      (pow_le_pow_left₀ hp.le (NonGaussian.Threshold.axial_antitone hν (le_of_not_ge h)) 2).trans
        (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (by exact_mod_cast hR)))
    exact hm.trans (((div_le_iff₀ (sq_pos_of_pos hp)).mp
      (show _ ≤ D from le_max_right ..)).trans (mul_le_mul_of_nonneg_left hs' hD.le))

end Bubble

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant
end
