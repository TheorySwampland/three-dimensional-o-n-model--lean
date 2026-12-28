module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction.Spin
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Mixed
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Identity
import Mathlib.Tactic.Linarith

/-! A uniform lower bound on the aligned response in the original
lattice. It follows from two disjoint resamplings in the free state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay

open MeasureTheory StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Threshold (axial)
open Thermal.Dose (arm arm_translate arm_antitone arm_nonneg)
open Prediction (siteTest site_bound site_local gap gap_le gap_triangle gap_self gap_symm)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {r R : ℕ} {x y : Site}

private theorem center (x : Site) (r : ℕ) : x ∈ move x (box r) :=
  gap_le.mp ((gap_self _).le.trans (Nat.zero_le _))

private theorem separated (h : 2 * r + 1 < gap x y) :
    Disjoint (neighborhood (move x (box r))) (move y (box r)) := by
  apply Finset.disjoint_left.mpr
  intro z hz hz'
  have hxz := gap_le.mpr (Prediction.surround x r hz)
  have hyz := gap_le.mpr hz'
  have := gap_triangle x z y
  rw [gap_symm z y] at this
  omega

/-- Two separated spins can be resampled one box at a time, so their
coordinate correlation is bounded by the product of aligned responses. -/
theorem separated_pair (hν : IsFreeBoundaryState betaChi ν) (h : 2 * r + 1 < gap x y)
    (i : Fin 2) :
    (∫ σ, (σ x).val i * (σ y).val i ∂ν.toMeasure) ≤ arm betaChi (box r) 0 ^ 2 := by
  let A := move x (box r)
  let B := move y (box r)
  let f := siteTest x i
  let g := siteTest y i
  let R : C(SpinConfiguration 2, ℝ) := ⟨_, continuous_resample betaChi A f⟩
  have hd := Finset.disjoint_left.mp (separated h)
  have hy : y ∉ A := fun hy => hd (subset_neighborhood _ hy) (center y r)
  have hg (σ : SpinConfiguration 2) (η : Pattern 2 A) :
      g (fillRegion A σ η) = g σ := by
    change (fillRegion A σ η y).val i = (σ y).val i
    simp [fillRegion, hy]
  have hr (σ : SpinConfiguration 2) (η : Pattern 2 B) :
      R (fillRegion B σ η) = R σ := by
    apply site_local betaChi (center x r)
    intro z hz
    exact dite_eq_right (hd hz)
  have e : (∫ σ, (σ x).val i * (σ y).val i ∂ν.toMeasure) =
      ∫ σ, resample betaChi B g σ * R σ ∂ν.toMeasure := by
    refine (Thermal.Bond.exterior_pair hν A f g hg).trans ?_
    change (∫ σ, R σ * g σ ∂ν.toMeasure) = _
    simp_rw [mul_comm (R _) (g _)]
    exact Thermal.Bond.exterior_pair hν B g R hr
  rw [e]
  have hb : betaChi ∈ Set.Icc 0 betaChi := ⟨NonGaussian.Threshold.betaChi_pos.le, le_rfl⟩
  have b (z : Site) (σ : SpinConfiguration 2) :
      |resample betaChi (move z (box r)) (siteTest z i) σ| ≤ arm betaChi (box r) 0 :=
    (site_bound hb (center z r) i σ).trans (arm_translate betaChi (box r) z).le
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le_const (C := arm betaChi (box r) 0 ^ 2) ?_).trans_eq
    (by simp)
  refine ae_of_all _ fun σ => ?_
  rw [Real.norm_eq_abs, abs_mul, sq]
  exact mul_le_mul (b y σ) (b x σ) (abs_nonneg _) ((abs_nonneg _).trans (b y σ))

theorem axial_arm (hν : IsFreeBoundaryState betaChi ν) (h : 2 * r + 1 < R) :
    Real.sqrt (axial ν R) / 2 ≤ arm betaChi (box r) 0 := by
  let z : Site := Pi.single 0 (R : ℤ)
  have hz : gap 0 z = R := by
    have hm : (gap 0 z : ℝ) = R := by
      rw [Prediction.gap_cast, dist_zero_right]
      simp [z, Pi.norm_single]
    exact_mod_cast hm
  have hpair := separated_pair hν (x := 0) (y := z) (h.trans_eq hz.symm) 0
  obtain ⟨hr, hs, _⟩ := NonGaussian.Threshold.reflected hν
  have he := hs.coordinate_pair hr.stationary 0 0 z
  rw [sub_zero] at he
  change _ = axial ν R / ((2 : ℕ) : ℝ) at he
  erw [he, Nat.cast_ofNat] at hpair
  have ha := arm_nonneg NonGaussian.Threshold.betaChi_pos.le
    (show (0 : Site) ∈ box r from by simpa using center 0 r)
  apply le_of_sq_le_sq _ ha
  rw [div_pow, Real.sq_sqrt (NonGaussian.Threshold.axial_nonneg hν R)]
  linarith [sq_nonneg (arm betaChi (box r) 0)]

/-- A single bound valid across the trial window, using an auxiliary box
of twice the parent radius around each test site. -/
theorem arm_lower (hν : IsFreeBoundaryState betaChi ν) (c : Site) (hr : 1 ≤ r)
    (hx : x ∈ move c (box r)) :
    Real.sqrt (axial ν (8 * r)) / 2 ≤ arm betaChi (move c (box r)) x := by
  have hs : move c (box r) ⊆ move x (box (2 * r)) :=
    Prediction.move_inside (by
      rw [gap_symm x c]
      have := gap_le.mpr hx
      omega)
  have hu := arm_antitone NonGaussian.Threshold.betaChi_pos.le hs hx
  rw [arm_translate] at hu
  exact (axial_arm hν (by omega : 2 * (2 * r) + 1 < 8 * r)).trans hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay
end
