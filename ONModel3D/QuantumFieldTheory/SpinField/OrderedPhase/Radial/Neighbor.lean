module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Dot
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.NeighborBound
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Move
import Mathlib.Tactic.Abel

/-! Removing the radial cutoff on a nearest-neighbour bond in
embedding/association/longitudinal.md, lines 59–67. Start the bond at
zero so the two window shifts coincide exactly on the excluded diagonal.
Translate the resulting limit back to the requested bond. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial

open MeasureTheory ProbabilityTheory Longitudinal
open StatisticalMechanics (shift)
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 IsReflectionPositiveState)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {A : Finset (Fin N)} {x y : Site} {F : Spin N → ℝ}

private theorem local_origin (ν : ProbabilityMeasure (SpinConfiguration N)) (hF : Continuous F) :
    IsLocalL2 ν.toMeasure (Metric.closedBall 0 (0 : ℕ)) (fun σ => F (σ 0)) := by
  have hc : Continuous (fun σ : SpinConfiguration N => F (σ 0)) :=
    hF.comp (continuous_apply 0)
  refine ⟨hc.measurable, hc.memLp_of_hasCompactSupport (.of_compactSpace _), ?_⟩
  exact fun _ _ h => congrArg F (h 0 (Metric.mem_closedBall_self (by simp)))

theorem zeroCross_dot_translate (hr : IsReflectionPositiveState ν.toMeasure) (hF : Continuous F)
    (hz : ZeroCross ν.toMeasure (dot A x y) (fun σ => F (σ 0))) (u : Site) :
    ZeroCross ν.toMeasure (dot A (x + u) (y + u)) (fun σ => F (σ 0)) := by
  obtain ⟨_, hxy⟩ := local_dot ν.toMeasure A x y
  have ht := tendsto_windowCov_shift_sub hr hxy (local_origin ν hF) (abs_dot_le A x y) u
  unfold ZeroCross at hz ⊢
  simpa only [dot_shift, sub_add_cancel, add_zero] using ht.add hz

theorem zeroCross_dot_shift (hr : IsReflectionPositiveState ν.toMeasure) (hF : Continuous F)
    (hz : ZeroCross ν.toMeasure (dot A 0 0) (fun σ => F (σ 0))) (x : Site) :
    ZeroCross ν.toMeasure (dot A x x) (fun σ => F (σ 0)) := by
  simpa only [zero_add] using zeroCross_dot_translate hr hF hz x

theorem zeroCross_neighbor (hr : IsReflectionPositiveState ν.toMeasure) (hg : IsGibbsState β ν)
    (hβ : 0 < β) (hAc : Aᶜ.Nonempty) (hF : Continuous F)
    (hr₀ : ∀ i a, 0 ≤ covariance (dot A i i) (fun σ => F (σ a)) ν.toMeasure)
    (hp : ∀ i j a, 0 ≤ covariance (plus A i j) (fun σ => F (σ a)) ν.toMeasure)
    (hm : ∀ i j a, 0 ≤ covariance (minus A i j) (fun σ => F (σ a)) ν.toMeasure)
    (hlo : ∀ i j a (ε : ℝ), ε ∈ Set.Ioo (0 : ℝ) 1 →
      0 ≤ covariance (dot A i i + ε • clip (1 - dot A i i) (dot A i j) ε)
        (fun σ => F (σ a)) ν.toMeasure)
    (hhi : ∀ i j a (ε : ℝ), ε ∈ Set.Ioo (0 : ℝ) 1 →
      0 ≤ covariance (plus A i j - ε • clip (1 - dot A i i) (dot A i j) ε)
        (fun σ => F (σ a)) ν.toMeasure)
    (hz : ZeroCross ν.toMeasure (dot A 0 0) (fun σ => F (σ 0))) (hxy : Neighbors x y) :
    ZeroCross ν.toMeasure (dot A x y) (fun σ => F (σ 0)) := by
  have hn (i : Site) : Neighbors i (i + (y - x)) := by
    obtain ⟨d, h | h⟩ := hxy
    · refine ⟨d, Or.inl ?_⟩
      rw [h]
      abel
    · refine ⟨d, Or.inr ?_⟩
      rw [h]
      abel
  suffices h : ZeroCross ν.toMeasure (dot A 0 (y - x)) (fun σ => F (σ 0)) by
    simpa only [zero_add, sub_add_cancel] using zeroCross_dot_translate hr hF h x
  obtain ⟨q, hq⟩ := local_dot ν.toMeasure A 0 (y - x)
  obtain ⟨r, hr'⟩ := local_dot ν.toMeasure Aᶜ 0 0
  have hC : IsLocalL2 ν.toMeasure (Metric.closedBall 0 (max r q : ℕ)) (dot A 0 (y - x)) :=
    hq.mono (Metric.closedBall_subset_closedBall (Nat.cast_le.mpr (le_max_right _ _)))
  have hT : IsLocalL2 ν.toMeasure (Metric.closedBall 0 (max r q : ℕ)) (1 - dot A 0 0) := by
    rw [show 1 - dot A 0 0 = dot Aᶜ 0 0 from funext fun σ => (dot_compl A 0 σ).symm]
    exact hr'.mono (Metric.closedBall_subset_closedBall (Nat.cast_le.mpr (le_max_left _ _)))
  have ht : ∀ᵐ σ ∂ν.toMeasure, 0 < (1 - dot A 0 0) σ :=
    (dot_lt_one_ae hg hAc 0).mono fun _ h => sub_pos.mpr h
  have hX := local_origin ν hF
  have hb := abs_dot_le A 0 (y - x)
  refine ZeroCross.of_clip hr hT hC hX ht hb fun ε hε => ?_
  obtain ⟨_, hd⟩ := local_dot ν.toMeasure A 0 0
  refine hz.of_domination_offDiagonal hr hd.memLp
    (isLocalL2_clip hT hC ht hb hε.1).memLp hX.memLp
    (C := ((N.val : ℝ) / β + 12) / ε) fun i a hia => ?_
  have he : clip (1 - dot A 0 0) (dot A 0 (y - x)) ε ∘ shift i =
      clip (1 - dot A i i) (dot A i (i + (y - x))) ε := by
    funext σ
    simp only [Function.comp_apply, clip, Pi.sub_apply, Pi.one_apply, dot, shift, add_zero]
  have ha : (fun σ : SpinConfiguration N => F (σ 0)) ∘ shift a = fun σ => F (σ a) := by
    funext σ
    simp only [Function.comp_apply, shift, add_zero]
  rw [he, ha, dot_shift, zero_add]
  exact clip_bound hβ hg A hF hia (hn i) (hr₀ i a) (fun j => hp i j a) (fun j => hm i j a)
    hε.1 (hlo i _ a ε hε) (hhi i _ a ε hε)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial
end
