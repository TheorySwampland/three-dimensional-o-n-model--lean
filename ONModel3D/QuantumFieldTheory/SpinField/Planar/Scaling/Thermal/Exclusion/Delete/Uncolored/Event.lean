module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Uncolored.View
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Reweight.Kernel

/-! Resolve a Borel record into its finite internal bond tables. The
same spin representative is used for every law being compared. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Uncolored

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open Stress.Fixed.Gap
open Arm (BondState connected)
open Bond (Sample)
open scoped Classical Topology
open Single (likelihood continuous_likelihood likelihood_nonneg)
open NonGaussian.Threshold (betaChi_pos)

variable {A : Finset Site} {i : Fin 2} {E : Set Sample}

def mark (w : BondState A) (E : Set Sample) (σ : SpinConfiguration 2) : ℝ :=
  (event w E).indicator (fun _ => 1) σ

theorem mark_mem (w : BondState A) (E : Set Sample) (σ : SpinConfiguration 2) :
    mark w E σ ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases h : σ ∈ event w E <;> simp [mark,h]

theorem measurable_mark (h : Uncolored A i E) (w : BondState A) :
    Measurable (mark w E) :=
  measurable_const.indicator (h.measurable_event _)

theorem chance_eq (h : Uncolored A i E) (σ : SpinConfiguration 2) :
    Bond.chance (fun _ => betaChi) E σ =
      ∑ w : BondState A, likelihood (fun _ => betaChi) w σ * mark w E (fold w i σ) := by
  let J : LatticeBond → ℝ := fun _ => betaChi
  let S := Finset.univ.filter fun w : BondState A => fold w i σ ∈ event w E
  let F (w : BondState A) := Bond.restrict A ⁻¹' {w}
  have hd : Set.PairwiseDisjoint (↑S) F := by
    intro u _ v _ hu
    exact Set.disjoint_left.mpr fun ω h h' => hu
      ((show Bond.restrict A ω = u from h).symm.trans (show Bond.restrict A ω = v from h'))
  have hm (w : BondState A) (_ : w ∈ S) : MeasurableSet (F w) :=
    Bond.measurable_restrict A (measurableSet_singleton _)
  have he : E =ᵐ[Bond.kernel J σ] ⋃ w ∈ S, F w := by
    filter_upwards [Bond.keeps J σ] with ω hω
    rw [h.mem_event ω,hω]
    simp [F,S]
  change (Bond.kernel J σ).real E = _
  rw [measureReal_congr he, measureReal_biUnion_finset hd hm]
  unfold S
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ => ?_
  unfold F
  rw [Bond.cylinder (show 0 ≤ J from fun _ => betaChi_pos.le)]
  by_cases hx : fold w i σ ∈ event w E <;> simp [hx,mark,likelihood,J]

theorem probability (h : Uncolored A i E) (μ : ProbabilityMeasure (SpinConfiguration 2)) :
    (Bond.law (fun _ => betaChi) μ).toMeasure.real E =
      ∑ w : BondState A, ∫ σ, likelihood (fun _ => betaChi) w σ *
        mark w E (fold w i σ) ∂μ.toMeasure := by
  rw [Bond.event_probability _ _ h.measurable]
  simp_rw [h.chance_eq]
  refine integral_finsetSum _ fun w _ => ?_
  have hf := continuous_likelihood (fun _ => betaChi) w
  have hi := hf.integrable_of_hasCompactSupport
    (μ := μ.toMeasure) (HasCompactSupport.of_compactSpace _)
  refine hi.mul_bdd ((h.measurable_mark w).comp (continuous_fold w i).measurable).aestronglyMeasurable
    (c := 1) (.of_forall fun σ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mark_mem _ _ _).1]
  exact (mark_mem _ _ _).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Uncolored
end
