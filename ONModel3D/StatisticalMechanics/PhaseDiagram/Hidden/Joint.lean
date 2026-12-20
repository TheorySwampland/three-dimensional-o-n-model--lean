module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden.Equality
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden.LinearBound
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden.TiltBound
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden.JointLaw
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden.OuterTilt
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden.Fiber
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden.Reconstruction

/-! Bond lowering and square reconstruction for a stationary spherical
background, continuity/resample.md (4) and continuity/state.md, lines
19–23. The equality of joint laws retains the whole projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Hidden

open QuantumFieldTheory.SpinField.Critical
open Activation (Record pr)
open Charge (coord)
open scoped ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {hij : i ≠ j} {β : ℝ}
    {μ ν : ProbabilityMeasure (SpinConfiguration N)}

theorem Aligned.planeTilt_eq (h : Aligned hij β μ ν) (hN : 3 ≤ N.val) (hβ : 0 < β)
    (H : C(Record i j,ℝ)) (hH : ∀ U, 0 ≤ H U)
    {S : Finset LatticeBond} {d : LatticeBond → ℝ} (hd : ∀ e ∈ S, d e ∈ Set.Icc 0 β) :
    readings μ (weighted H (planeTilt i j S d)) =
      readings ν (weighted H (planeTilt i j S d)) := by
  let G := fun e : LatticeBond => weighted H (planeBond i j e)
  refine h.retains.readings_eq_of_linear_bound _ (∑ e ∈ S, d e • G e)
    (Real.exp (3 * ∑ e ∈ S, d e)) ?_ ?_
  · rw [readings_sum_smul,readings_sum_smul]
    exact Finset.sum_congr rfl fun e _ => congrArg (d e * ·) (h.bond_eq hN hβ e H)
  · filter_upwards [eventually_inside S] with D hD
    rw [readings_sum_smul,readings_sum_smul,← Finset.sum_sub_distrib]
    simp only [← mul_sub]
    exact alignedUpdate_tilt_bound hij hβ.le h.source H hH hD hd

theorem Aligned.joint (h : Aligned hij β μ ν) (hN : 3 ≤ N.val) (hβ : 0 < β) :
    μ.toMeasure.map (fun σ => (pr i j σ, bondField N σ)) =
      ν.toMeasure.map (fun σ => (pr i j σ, bondField N σ)) := by
  apply jointLaw_eq_of_tilt hβ
  intro H hH S d hd
  obtain ⟨K,hK,he⟩ := exists_plane_weight hij H hH S d
  simp_rw [he]
  exact h.planeTilt_eq hN hβ K hK hd

/-- A test invariant under a common planar rotation and conjugation
of the hidden coordinates, for fixed projected coordinates. -/
def Invariant (i j : Fin N) (F : SpinConfiguration N → ℝ) : Prop :=
  ∀ σ τ, pr i j σ = pr i j τ → ∀ a : Circle,
    ((∀ x, coord i j (τ x) = (a : ℂ) * coord i j (σ x)) ∨
      (∀ x, coord i j (τ x) = (a : ℂ) * conj (coord i j (σ x)))) → F σ = F τ

theorem Aligned.integral_eq (h : Aligned hij β μ ν) (hN : 3 ≤ N.val) (hβ : 0 < β)
    {F : SpinConfiguration N → ℝ} (hf : Continuous F) (hi : Invariant i j F) :
    (∫ σ, F σ ∂μ.toMeasure) = ∫ σ, F σ ∂ν.toMeasure := by
  apply integral_eq_of_jointLaw hij h.source h.gibbs (h.joint hN hβ) hf
  intro σ τ hs hr hp he
  obtain ⟨a,ha⟩ := recover_angle hij hs hr hp he
  exact hi σ τ hp a ha

theorem Aligned.projected_integral_eq (h : Aligned hij β μ ν) (hN : 3 ≤ N.val) (hβ : 0 < β)
    {F : SpinConfiguration N → ℝ} (hf : Continuous F) (hi : Invariant i j F)
    (H : C(Record i j,ℝ)) :
    (∫ σ, H (pr i j σ) * F σ ∂μ.toMeasure) = ∫ σ, H (pr i j σ) * F σ ∂ν.toMeasure := by
  apply h.integral_eq hN hβ ((H.continuous.comp (Activation.continuous_pr i j)).mul hf)
  intro σ τ hp a ha
  exact congrArg₂ (· * ·) (congrArg H hp) (hi σ τ hp a ha)

theorem exists_aligned_invariants (hij : i ≠ j) (hN : 3 ≤ N.val) (hβ : 0 < β)
    (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ) :
    ∃ ν, Aligned hij β μ ν ∧ ∀ F : SpinConfiguration N → ℝ,
      Continuous F → Invariant i j F → (∫ σ, F σ ∂μ.toMeasure) = ∫ σ, F σ ∂ν.toMeasure := by
  obtain ⟨ν,h⟩ := exists_aligned hij ht hg
  exact ⟨ν,h,fun _ => h.integral_eq hN hβ⟩

end Hidden

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
