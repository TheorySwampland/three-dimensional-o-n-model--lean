module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Sparse.Classify
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Transfer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Deficit
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Marginal
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Wick.Result
import Mathlib.Tactic.Linarith

/-! The joint conclusion in one explicit unit, with one exponent
read on the axis of the selected law. Selection and inversion were
derived separately from the same comparison on the raw lattice. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Sparse

open Critical Critical.Interaction Collision Filter NonGaussian QFTInfra.WightmanAxiom
open Reflect (index)

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2} {η : ℝ}
    (h : Comparison ν) (hg : Growth ν η) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0)

include h hg hν hS hp

theorem Comparison.limit (hQ : Q ∈ clusterLaws ν S p) :
    ∃ (M : MomentFamily 2) (W : JointDistribution 2 (Fin 2)),
      IsConformalScalingLimit ν S (axialUnit hν) (normalizedLaw Q) M W (normalizedKernel Q) (index Q) ∧
      ClassifiesScalingLimits ν S (axialUnit hν) (normalizedLaw Q) W (index Q) := by
  have ht := h.tests hg hν hS hp
  obtain ⟨hs, hc⟩ := h.primary hg hν hS hp hQ
  obtain ⟨hd, he, hu, hcov⟩ := hg.calibrated hν hS hp hQ hs
  obtain ⟨M, W, hr, hk⟩ := normalized_reconstruction hν hS hp hQ hu
  have hl := full_of_subsingleton hν hS hp (ht.subsingleton hg hν hS hp) hQ
  obtain ⟨hn, hv⟩ := cluster_unit hν hS hp hQ
  obtain ⟨_, _, _, hg', _⟩ := transfer hν hS hp hl hn hv
  have hp' := inv_pos.mpr (Real.sqrt_pos.mpr hu)
  have hn' : IsNondegenerate (normalizedLaw Q) := nondegenerate_map_smul hn hp'
  have hneg (e : SpinSpace 2) (h₁ : ‖e‖ = 1) (f : Fin 4 → RealTest) (hf : IsQuartet f) :
      fourthCumulant (normalizedLaw Q) e f < 0 := by
    rw [normalizedLaw, fourthCumulant_map_smul]
    exact mul_neg_of_pos_of_neg (pow_pos hp' _) (hg' e h₁ f hf).2.1
  have hunit (i : Fin 2) : ‖EuclideanSpace.single i (1:ℝ)‖ = 1 :=
    (PiLp.norm_single 2 (β := fun _ : Fin 2 => ℝ) i 1).trans norm_one
  have hng := marginal_of_fourth_ne hn' (hneg _ (hunit 0)
    (fun _ => plateau) (fun _ => ⟨plateau_ne_zero, plateau_nonneg⟩)).ne
  obtain ⟨h₄, h₂⟩ := Wick.of_component_negative hr.1 hr.2.2.1 hr.2.2.2.1 fun i =>
    hneg _ (hunit i)
  obtain ⟨hm, ho, _⟩ := normalized_regular hν hS hp hQ hu
  have hsc := normalized_scales hs hu
  have hK := normalized_conformal hc
  have hw := hg.normalized_moments hν hS hp hQ hs
  exact ⟨M, W, ⟨ht.field hg hν hS hp hQ, hn', hng, hr, h₂, h₄, hneg,
    by linarith only [hd, hg.gap], by linarith only [he, hg.gap], hsc, ho,
    conformal_law hm hr hsc hK hw, hcov, hk, normalized_analytic hν hS hp hQ,
    hK, normalized_twoPoint hν hS hp hQ hu hs, hw⟩, h.classifies hg hν hS hp hQ hr⟩

omit hp in
theorem Comparison.exists_limit :
    ∃ (μ : FieldLaw 2) (M : MomentFamily 2) (W : JointDistribution 2 (Fin 2))
      (K : Kernel 2) (d : ℝ),
      IsConformalScalingLimit ν S (axialUnit hν) μ M W K d ∧
      ClassifiesScalingLimits ν S (axialUnit hν) μ W d := by
  obtain ⟨Q, hQ⟩ := cluster_nonempty hν hS plateau_ne_zero
  obtain ⟨M, W, ht⟩ := h.limit hg hν hS plateau_ne_zero hQ
  exact ⟨_, M, W, _, _, ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Sparse
