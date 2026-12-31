module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Ball
public import ONModel3D.StatisticalMechanics.CenterPlane.Observed
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-! Exterior observations in the full lattice spin law. Each projection
uses all the spins outside the specified region. The Euclidean ball is
open, including at nonintegral radii. Centering is left to the caller. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection

open MeasureTheory CenterPlane
open QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond (ball ball_mono)
open scoped InnerProductSpace

abbrev State := ProbabilityMeasure (SpinConfiguration 2)
abbrev Space (ν : State) := Lp ℝ 2 ν.toMeasure

variable (ν : State)

def vec : C(SpinConfiguration 2, ℝ) →ₗ[ℝ] Space ν :=
  (ContinuousMap.toLp 2 ν.toMeasure ℝ).toLinearMap

def visible (A : Set Site) : Submodule ℝ (Space ν) :=
  lpMeas ℝ ℝ (observed 2 A) 2 ν.toMeasure

instance (A : Set Site) : CompleteSpace (visible ν A) := by
  have : Fact (observed 2 A ≤ (inferInstance : MeasurableSpace (SpinConfiguration 2))) := ⟨observed_le _ _⟩
  unfold visible
  infer_instance

theorem visible_mono : Monotone (visible ν) :=
  fun _ _ h _ hf => mem_lpMeas_iff_aestronglyMeasurable.mpr
    ((mem_lpMeas_iff_aestronglyMeasurable.mp hf).mono (observed_mono h))

theorem vec_ae (X : C(SpinConfiguration 2, ℝ)) : vec ν X =ᵐ[ν.toMeasure] X :=
  ContinuousMap.coeFn_toLp _ _

theorem vec_mem {A : Set Site} {X : C(SpinConfiguration 2, ℝ)} (h : DependsOn X A) :
    vec ν X ∈ visible ν A :=
  mem_lpMeas_iff_aestronglyMeasurable.mpr
    ((measurable_observed X.continuous.measurable h).stronglyMeasurable.aestronglyMeasurable.congr
      (vec_ae ν X).symm)

abbrev outside (A : Finset Site) : Submodule ℝ (Space ν) := visible ν (A : Set Site)ᶜ

theorem outside_anti : Antitone (outside ν) :=
  fun _ _ h => visible_mono ν (Set.compl_subset_compl.mpr (Finset.coe_subset.mpr h))

def P (r : ℝ) : Space ν →L[ℝ] Space ν := (outside ν (ball r)).starProjection

def D (X : C(SpinConfiguration 2, ℝ)) (r : ℝ) : ℝ := ‖P ν r (vec ν X)‖

theorem P_fixed {r : ℝ} {X : C(SpinConfiguration 2, ℝ)}
    (h : DependsOn X (ball r : Set Site)ᶜ) : P ν r (vec ν X) = vec ν X :=
  Submodule.starProjection_eq_self_iff.mpr (vec_mem ν h)

theorem P_inner (r : ℝ) (v w : Space ν) :
    ⟪P ν r v,w⟫_ℝ = ⟪v,P ν r w⟫_ℝ :=
  Submodule.inner_starProjection_left_eq_right _ _ _

theorem P_contract (r : ℝ) (v : Space ν) : ‖P ν r v‖ ≤ ‖v‖ :=
  Submodule.norm_starProjection_apply_le _ _

theorem P_tower {r s : ℝ} (hrs : r ≤ s) (v : Space ν) :
    P ν s (P ν r v) = P ν s v :=
  DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le
    (outside_anti ν (ball_mono hrs))) v

theorem D_anti (X : C(SpinConfiguration 2, ℝ)) : Antitone (D ν X) := by
  intro r s h
  rw [D, D, ← P_tower ν h]
  exact P_contract ν _ _

theorem D_le (X : C(SpinConfiguration 2, ℝ)) (r : ℝ) : D ν X r ≤ ‖vec ν X‖ :=
  P_contract ν _ _

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection
end
