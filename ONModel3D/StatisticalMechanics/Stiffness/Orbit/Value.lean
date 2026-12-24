module

public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Flow
public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Trace

/-! The value of the limiting slope. For the current without its spin part the mean
drift and the two covariances combine to the boundary functional times the
coefficient of the gradient part of the residual current,
continuity/ordered-current.md, (5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit

open Filter MeasureTheory QFTInfra.Foundation
open Joint (Compact Test grad div dot angle cur spin jointField drift variation covariance residual
  HasSystems HasSpinPair)
open Markov (level)
open CenterPlane (observed)
open QuantumFieldTheory.SpinField.OrderedPhase (Scale newtonPair newtonPair_symm newtonPair_smul_left
  newtonPair_smul_right)
open QuantumFieldTheory.SpinField.Critical (RealTest)
open scoped InnerProductSpace Topology

variable {N : ℕ+} {β κ c m a q : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T : SpinSpace N →L[ℝ] SpinSpace N} {y : SpinSpace N} {b : RealTest} {u : Fin 3 → RealTest}

theorem flip_residual (q : ℝ) (u : Fin 3 → RealTest) :
    Joint.flip (.axis 0) (residual q u) = residual q (mirrorField u) := by
  funext i
  cases i with
  | none =>
    change mirrorTest (residual q u none) = residual q (mirrorField u) none
    rw [Joint.residual_none, Joint.residual_none, map_smul, div_mirrorField]
  | some i =>
    have h (w : Fin 3 → RealTest) (j : Fin 3) : residual q w (some j) = w j :=
      congrFun (Joint.currentPart_residual q w) j
    have h1 := congrFun (flip_cur u) (some i)
    ext p
    rw [h, Joint.flip_some_apply]
    have h2 := congrArg (fun f : RealTest => f p) h1
    rw [Joint.flip_some_apply] at h2
    simpa only [h, Joint.cur_some] using h2

theorem covariance_residual_cur (κ c m a q : ℝ) (u w : Fin 3 → RealTest) :
    covariance κ c m a (residual q u) (cur w) =
      κ * dot u w + (c - κ - m * q) * newtonPair (div u) (div w) := by
  have h (g : RealTest) : newtonPair g (0 : RealTest) = 0 := by
    rw [← zero_smul ℝ (0 : RealTest), newtonPair_smul_right, zero_mul]
  have h1 : Joint.currentPart (cur w) = w := rfl
  simp only [covariance, Joint.currentPart_residual, h1, Joint.cur_none, h, Joint.residual_none,
    newtonPair_smul_right]
  rw [newtonPair_symm (div w) (div u)]
  ring

theorem variation_residual (c m q : ℝ) (b : RealTest) (u : Fin 3 → RealTest) :
    variation c m b (residual q u) = (c - m * q) * dot u (grad b) := by
  have h1 : (fun i => residual q u (some i)) = u := Joint.currentPart_residual q u
  have h2 : ∫ p, b p * residual q u none p = -(q * dot u (grad b)) := by
    rw [Joint.residual_none, Joint.dot_comm, Joint.dot_grad, mul_neg, neg_neg, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun p => ?_)
    change b p * (q * div u p) = _
    ring
  rw [variation, h1, h2, Joint.dot_comm]
  ring

/-- The three terms of the mean slope for one cutoff. -/
theorem value_eq (κ c m a q : ℝ) {d : ℝ} (hl : ∀ i, IsBelow d (u i))
    (hb : HasCompactSupport (⇑b)) {η : ℝ} (hη : 0 < η) (h2 : η < -d / 2) :
    variation c m b (residual q u) -
      covariance κ c m a (residual q u) (cur (cutField (below η) (grad b))) +
        covariance κ c m a (Joint.flip (.axis 0) (residual q u)) (cur (cutField (below η) (grad b))) =
      (c - κ - m * q) * (dot u (grad b) -
        newtonPair (oddPart u) (div (cutField (below η) (grad b)))) := by
  have hg := Joint.compact_grad hb
  let w := cutField (below η) (grad b)
  have h3 : dot u w = dot u (grad b) := by
    refine Finset.sum_congr rfl fun i _ => integral_congr_ae (.of_forall fun p => ?_)
    change u i p * cut (below η) (grad b i) p = _
    rw [cut_apply (contDiff_below η) (hg i)]
    rcases le_or_gt (p 0) d with h | h
    · rw [below_one hη (by linarith), one_mul]
    · simp only [hl i p h, zero_mul]
  have h4 : dot (mirrorField u) w = 0 := by
    refine Joint.System.dot_zero_of_disjoint fun i p => ?_
    rcases le_or_gt (p 0) (-η) with h | h
    · have h5 := hl i (back p) (by rw [back_zero]; linarith)
      change turnSign i * u i (back p) * _ = 0
      rw [h5, mul_zero, zero_mul]
    · rw [show w i p = 0 from isBelow_cut hη (hg i) p h, mul_zero]
  rw [flip_residual, variation_residual, covariance_residual_cur, covariance_residual_cur, h3, h4,
    div_mirrorField, oddPart, newtonPair_sub_left]
  ring

/-- The means of the slope converge to the boundary functional. -/
theorem tendsto_slope_mean (hβ : 0 < β) (hν : IsPhase β ν) (hT : T.adjoint = -T)
    (hS : HasSystems β ν T y κ (Ward.contact β ν T T 0) ⟪y, T (magnetization ν)⟫_ℝ)
    (ha : HasSpinPair ν y a) (q : ℝ) (hu : Compact u) {d : ℝ} (hd : d < 0)
    (hl : ∀ i, IsBelow d (u i)) (hb : HasCompactSupport (⇑b))
    {P : Scale → Finset PhaseDiagram.LatticeBond} (hP : ∀ r, Covers (P r) r b hb) :
    Tendsto (fun r => ∫ σ, condSlope (observed N (level 0 0)) ν.toMeasure
      (first β (Ward.generator T hT) (P r) (angle r b hb))
      (jointField β T (magnetization ν) y r (residual q u)) (drift β T y r b (residual q u)) σ
        ∂ν.toMeasure) atTop
      (𝓝 ((Ward.contact β ν T T 0 - κ - ⟪y, T (magnetization ν)⟫_ℝ * q) * trace u b)) := by
  let e := Ward.contact β ν T T 0 - κ - ⟪y, T (magnetization ν)⟫_ℝ * q
  have h1 := (tendsto_trace hu hd hl hb).const_mul e
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h2 : ∀ᶠ η : ℝ in 𝓝[>] 0, η < -d / 2 := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by linarith))
  have hpos : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η := self_mem_nhdsWithin
  obtain ⟨η, ⟨h3, h4⟩, h5, h6⟩ := ((Metric.tendsto_nhds.mp h1 (ε / 2) (by positivity)).and
    (slope_mean_near hβ hν hT hS ha hb hP (Joint.compact_residual q hu) hd (below_residual hl q)
      (show 0 < ε / 4 by positivity)) |>.and (hpos.and h2)).exists
  filter_upwards [h4] with r h7
  rw [value_eq _ _ _ _ _ hl hb h5 h6] at h7
  rw [Real.dist_eq] at h3 ⊢
  have h8 := abs_lt.mp h3
  have h9 := abs_le.mp h7
  change |_ - e * trace u b| < ε
  refine abs_lt.mpr ⟨?_, ?_⟩ <;> linarith [h8.1, h8.2, h9.1, h9.2]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit
end
