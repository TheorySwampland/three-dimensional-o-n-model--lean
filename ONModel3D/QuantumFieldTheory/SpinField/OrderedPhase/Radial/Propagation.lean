module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Association
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Neighbor
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.BondTilt
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.TiltWindow

/-! Propagation of the radial limit in continuity/small.md, lines 62–96.
Keep the comparison hypotheses on the original lattice sites. In a window
the two factors of the product and the cutoff move by the same shift. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial

open MeasureTheory ProbabilityTheory Longitudinal
open StatisticalMechanics (shift)
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState IsLocalL2)

variable {N : ℕ+}

structure Comparisons (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration N))
    (A : Finset (Fin N)) (F : Spin N → ℝ) : Prop where
  diag : ∀ i a, 0 ≤ covariance (dot A i i) (fun σ => F (σ a)) ν.toMeasure
  upper : ∀ i j a, 0 ≤ covariance (plus A i j) (fun σ => F (σ a)) ν.toMeasure
  lower : ∀ i j a, 0 ≤ covariance (minus A i j) (fun σ => F (σ a)) ν.toMeasure
  lowClip : ∀ i j a (ε : ℝ), ε ∈ Set.Ioo (0 : ℝ) 1 →
    0 ≤ covariance (dot A i i + ε • clip (1 - dot A i i) (dot A i j) ε)
      (fun σ => F (σ a)) ν.toMeasure
  highClip : ∀ i j a (ε : ℝ), ε ∈ Set.Ioo (0 : ℝ) 1 →
    0 ≤ covariance (plus A i j - ε • clip (1 - dot A i i) (dot A i j) ε)
      (fun σ => F (σ a)) ν.toMeasure
  tilt : ∀ i j l a : Site, Neighbors j l → ∀ δ : ℝ, |δ| < β/2 →
    Positive ν.toMeasure (fun σ => Real.exp (δ * dot A j l σ)) (dot A i j) (fun σ => F (σ a))
  clipPair : ∀ i j l a : Site, ∀ ε : ℝ, 0 < ε →
    0 ≤ covariance (clip (dot A j j) (dot A i l) ε) (fun σ => F (σ a)) ν.toMeasure ∧
    ε * covariance (clip (dot A j j) (dot A i l) ε) (fun σ => F (σ a)) ν.toMeasure ≤
      2 * covariance (dot A i j * dot A j l) (fun σ => F (σ a)) ν.toMeasure

variable {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {A : Finset (Fin N)} {F : Spin N → ℝ}

theorem Comparisons.propagate (h : Comparisons β ν A F) (hr : IsReflectionPositiveState ν.toMeasure)
    (hg : IsGibbsState β ν) (hβ : 0 < β) (hA : A.Nonempty) (hAc : Aᶜ.Nonempty) (hF : Continuous F)
    (hz : ZeroCross ν.toMeasure (dot A 0 0) (fun σ => F (σ 0))) :
    ∀ i j, ZeroCross ν.toMeasure (dot A i j) (fun σ => F (σ 0)) := by
  let X (σ : SpinConfiguration N) := F (σ 0)
  have hc : Continuous X := hF.comp (continuous_apply 0)
  have hX : IsLocalL2 ν.toMeasure (Metric.closedBall 0 (0 : ℕ)) X := by
    refine ⟨hc.measurable, hc.memLp_of_hasCompactSupport (.of_compactSpace _), ?_⟩
    exact fun _ _ he => congrArg F (he 0 (Metric.mem_closedBall_self (by simp)))
  have hs (a : Site) : X ∘ shift a = fun σ => F (σ a) := by
    funext σ
    simp only [Function.comp_apply, X, shift, add_zero]
  have hedge (i j : Site) (hij : Neighbors i j) : ZeroCross ν.toMeasure (dot A i j) X :=
    zeroCross_neighbor hr hg hβ hAc hF h.diag h.upper h.lower h.lowClip h.highClip hz hij
  refine zeroCross_of_neighbors hr (local_dot ν.toMeasure A) hX (dot_pos_ae hg hA) (abs_dot_le A)
    (zeroCross_dot_shift hr hF hz) hedge ?_ ?_
  · intro i j l _ _ _ hij hjl
    obtain ⟨r, hu⟩ := local_dot ν.toMeasure A i j
    obtain ⟨s, hv⟩ := local_dot ν.toMeasure A j l
    have hH : IsLocalL2 ν.toMeasure (Metric.closedBall 0 (max r s : ℕ)) (dot A i j) :=
      hu.mono (Metric.closedBall_subset_closedBall (Nat.cast_le.mpr (le_max_left _ _)))
    have hB : IsLocalL2 ν.toMeasure (Metric.closedBall 0 (max r s : ℕ)) (dot A j l) :=
      hv.mono (Metric.closedBall_subset_closedBall (Nat.cast_le.mpr (le_max_right _ _)))
    rw [mul_comm]
    refine zeroCross_mul_of_tilt hr hH hB hX (abs_dot_le A i j) (abs_dot_le A j l)
      hij (hedge j l hjl) hβ fun δ hδ R => ?_
    refine window_tilt_nonneg hr ((continuous_dot A j l).const_mul δ).rexp
      (continuous_dot A i j) hc ?_ R
    intro a
    simpa only [Positive, X, shift, add_zero, mul_assoc, ge_iff_le] using h.tilt i j l a hjl δ hδ
  · intro i j l _ _ _ _ ε hε u a _
    rw [hs]
    exact h.clipPair (u + i) (u + j) (u + l) a ε hε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial
end
