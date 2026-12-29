module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Reverse.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Reading
import Mathlib.Tactic.Linarith

/-! The Euclidean wall lies between the selected inner cube and
the observation box. A sixth moment gives a uniform cutoff for its
first absolute moment. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Reverse

open Critical NonGaussian MeasureTheory Filter
open Stress.Fixed Stress.Fixed.Construction
open Displacement.Posterior
open Displacement.Report (wall)
open scoped Topology

open StatisticalMechanics (integral_updateLaw)

variable {ν : Bond.State} {n m : ℕ} {a T : ℝ} {F : Observable}

theorem geometry (ha : 0 < a) (hm : 0 < m) (hn : 64*m ≤ ⌊a * (n:ℝ)⌋₊) :
    box (m-1) ⊆ Bond.ball (Bond.width a n) ∧
    Bond.ball (Bond.width a n) ⊆ box ⌊a * (n:ℝ)⌋₊ := by
  have hl : ((64*m:ℕ):ℝ) ≤ a * (n:ℝ) :=
    (Nat.cast_le.mpr hn).trans (Nat.floor_le (by positivity))
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have ht : ((m-1:ℕ):ℝ) ≤ m := Nat.cast_le.mpr (Nat.sub_le ..)
  have hu := Nat.lt_floor_add_one (a * n)
  push_cast at hl
  constructor
  · exact Bond.box_subset_ball (by unfold Bond.width; linarith)
  · refine (Finset.filter_subset _ _).trans (Cut.box_subset (Nat.ceil_le.mpr ?_))
    unfold Bond.width
    linarith

theorem projection (ν : Bond.State) (n : ℕ) (r : ℝ) :
    gibbsAverage (Bond.ball r) (normalized ν n) =
      fun σ => -(Unit.p ν n)⁻¹ * Bond.wall ν r 0 σ := by
  funext σ
  rw [Bond.wall_origin]
  simp only [gibbsAverage,normalized,Pi.smul_apply,smul_eq_mul,integral_const_mul]
  exact congrArg (-(Unit.p ν n)⁻¹ * ·) (integral_updateLaw betaChi _ σ (Unit.U ν 0))

theorem square_le (hF : Continuous F) (n : ℕ) :
    normMoment n 2 F ≤ 1 + normMoment n 6 F := by
  have h (k : ℕ) : Integrable (fun ω => |F ω|^k) (freeCube n).toMeasure :=
    (hF.abs.pow k).integrable_of_hasCompactSupport (.of_compactSpace _)
  refine (integral_mono (h 2) ((integrable_const (1:ℝ)).add (h 6)) ?_).trans_eq ?_
  · intro σ
    change |F σ|^2 ≤ 1 + |F σ|^6
    rcases le_total |F σ| 1 with he|he
    · exact (pow_le_one₀ (abs_nonneg _) he).trans
        (le_add_of_nonneg_right (by positivity))
    exact (pow_le_pow_right₀ he (by decide : 2 ≤ 6)).trans (le_add_of_nonneg_left zero_le_one)
  rw [integral_add' (integrable_const _) (h 6),integral_const,probReal_univ,one_smul]
  rfl

theorem excess_le (hF : Continuous F) (n : ℕ) (hT : 0 < T) :
    (∫ σ, max (|F σ|-T) 0 ∂(freeCube n).toMeasure) ≤ normMoment n 2 F / T := by
  rw [normMoment,← integral_div]
  apply integral_mono_of_nonneg (.of_forall fun _ => le_max_right _ _)
    (((hF.abs.pow 2).div_const T).integrable_of_hasCompactSupport (.of_compactSpace _))
  filter_upwards with σ
  change max (|F σ|-T) 0 ≤ |F σ|^2 / T
  refine max_le ((le_div_iff₀ hT).mpr ?_) (by positivity)
  nlinarith only [sq_nonneg (|F σ|-T),mul_nonneg (abs_nonneg (F σ)) hT.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Reverse
