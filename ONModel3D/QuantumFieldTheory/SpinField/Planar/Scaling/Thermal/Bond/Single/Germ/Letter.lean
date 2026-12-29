module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ.InteriorWord
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Route.Path.Word

/-! Compare a single neutral real character with a finite family of
thermal bonds. Uniformity in both exterior sites permits Jensen's inequality. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi)
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Infrared (Observable)
open scoped Topology InnerProductSpace

variable {ν : Bond.State} {S : LatticeFamily} {I : Finset Site} {δ : ℝ}


open Uniqueness.Rank.Radial.Wall
open NonGaussian.Bridge.Arm (readCharge)
open XY (Charge)
open Infrared (Dipole)

variable {A : Dipole} {θ : Charge Site}

theorem letter_pair (hν : IsFreeBoundaryState betaChi ν) (hθ : θ ∈ neutral)
    (hd : 0 < δ) (hu : δ < 1) :
    ∃ E : Finset LatticeBond, ∃ C > (0:ℝ),
      ∀ x y, |mixedCov ν (cosine θ) (link x y)| ≤
        C * ∑ e ∈ E, (mixedCov ν (bondValue 2 e) (link x y))^(1-δ) := by
  obtain ⟨E,C,hc,hh⟩ := Route.word_comparison hν hθ hd hu
  refine ⟨E,C,hc,fun x y => ?_⟩
  rw [cosine_cov,abs_of_nonneg (Route.mark_nonneg hν _ _)]
  exact hh x y

theorem letter_sample (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (z : Spacing → Spacing) (hp : A.Admissible) (hθ : θ ∈ neutral)
    (hd : 0 < δ) (hu : δ < 1) :
    ∃ E : Finset LatticeBond, ∃ C > (0:ℝ), ∀ a : Spacing,
      let Y := Infrared.sample hS z a A
      |mixedCov ν (cosine θ) Y| ≤ C * (budget z a hp)^δ *
        ∑ e ∈ E, (mixedCov ν (bondValue 2 e) Y)^(1-δ) := by
  obtain ⟨E,C,hc,hh⟩ := letter_pair hν hθ hd hu
  refine ⟨E,C,hc,fun a => ?_⟩
  dsimp only
  rw [sample_spread hS z a hp]
  unfold spread
  rw [mixedCov_sum_right]
  let w := price z a A
  let T := supportPair a hp
  have hw (i) (_ : i ∈ T) : 0 ≤ w i := price_nonneg _ _ hp _
  calc
    _ ≤ ∑ j ∈ T, w j * (C * ∑ e ∈ E, (mixedCov ν (bondValue 2 e)
          (link j.1 j.2))^(1-δ)) := by
      refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j hj => ?_)
      rw [abs_mul,abs_of_nonneg (hw j hj)]
      exact mul_le_mul_of_nonneg_left (hh _ _) (hw j hj)
    _ = C * ∑ e ∈ E, ∑ j ∈ T, w j * (mixedCov ν (bondValue 2 e)
          (link j.1 j.2))^(1-δ) := by
      simp only [mul_left_comm _ C,Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ _ := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hc.le
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun e _ => ?_
      rw [mixedCov_sum_right]
      exact weighted_power T w _ hw (fun j _ => edge_nonneg hν e _ _) hd hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ
end
