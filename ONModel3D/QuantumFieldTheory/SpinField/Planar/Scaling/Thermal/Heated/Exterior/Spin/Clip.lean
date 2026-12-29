module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Spin.Clip.Volume
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Wall
import Mathlib.Tactic.Linarith

/-! The two sequences share the same threshold and the same bounded
continuous magnetic test. The quadratic tail is paid in the prediction law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Spin

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open Recovery (location)

open scoped BoundedContinuousFunction
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root.Pulse.Far
open scoped Topology

variable {ν : Bond.State} {S : LatticeFamily} {p : RealTest}
    {u v : ℕ → ℕ} {hu : ∀ i, 0 < u i} {hv : ∀ i, 0 < v i} {Q : FieldLaw 2}
    {a ε T : ℝ} {g : SpinTest 2} {n : ℕ}

private theorem trim_square (hT : 0 < T) (x : ℝ) : |x - trim T x| ≤ x^2 / T := by
  rw [trim_error hT]
  refine max_le ((le_div_iff₀ hT).mpr ?_) (div_nonneg (sq_nonneg _) hT.le)
  linarith only [sq_nonneg (|x|-T),sq_abs x,sq_nonneg x,sq_nonneg T]

private theorem clip_limit (hS : IsRawField S) (ha : 0 < a) (hT : 0 < T)
    (hg : ∀ x, a/2 ≤ ‖x‖ → g x = 0)
    (ht : Tendsto u atTop atTop)
    (hb : ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n,
      (∫ σ, reading ν S p n hn g σ ^ 2 ∂(freeCube ⌊a*(n:ℝ)⌋₊).toMeasure) ≤ ε * T) :
    Approx ν hS p u hu a (fun i => reading ν S p (u i) (hu i) g) ε (clippedTest hT g) := by
  filter_upwards [ht.eventually hb,(floor_large ht ha).eventually (eventually_gt_atTop 0)]
    with i hi hr
  refine ⟨clipped_local ν hS p hg (hu i) hT,?_⟩
  let r := ⌊a*(u i:ℝ)⌋₊
  let V := reading ν S p (u i) (hu i) g
  let F := Bond.sample ν hS p (reciprocal (u i) (hu i)) (clippedTest hT g)
  have hc : Continuous V := by
    unfold V
    rw [reading_eq ν hS p hg (hu i)]
    exact continuous_finsetSum _ fun _ _ => Signal.continuous_field ..
  have hf : Continuous F := F.continuous
  let μ := (freeCube r).toMeasure
  have he : Integrable (fun σ => V σ - F σ) μ :=
    (hc.sub hf).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hq : Integrable (fun σ => V σ ^ 2) μ :=
    (hc.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  refine (prediction_le_integral hr (hc.sub hf).measurable he).trans ?_
  refine (integral_mono he.abs (hq.div_const T) (fun σ => trim_square hT (V σ))).trans ?_
  rw [integral_div]
  exact (div_le_iff₀ hT).mpr (hi (hu i))

theorem common_clip {ν : Bond.State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {u v : ℕ → ℕ} {hu : ∀ i, 0 < u i} {hv : ∀ i, 0 < v i}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hu' : StrictMono u) (hv' : StrictMono v)
    (_hc : HasFieldLimit atTop (fun i => law ν S (probeUnit ν S p) (reciprocal (u i) (hu i))) Q)
    (_hd : HasFieldLimit atTop (fun i => law ν S (probeUnit ν S p) (reciprocal (v i) (hv i))) Q)
    {a : ℝ} (ha : 0 < a) (g : SpinTest 2) (hg : ∀ x, a/2 ≤ ‖x‖ → g x = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Bond.Test,
      Approx ν hS p u hu a (fun i σ => ((probeUnit ν S p (reciprocal (u i) (hu i))).val •
        S (reciprocal (u i) (hu i)) σ) g) ε F ∧
      Approx ν hS p v hv a (fun i σ => ((probeUnit ν S p (reciprocal (v i) (hv i))).val •
        S (reciprocal (v i) (hv i)) σ) g) ε F := by
  obtain ⟨B,hB,hb⟩ := bounded_second hν hS hp ha hg
  let T := B / ε
  have hT : 0 < T := div_pos hB hε
  rw [show B = ε * T by unfold T; rw [mul_div_cancel₀ _ hε.ne']] at hb
  exact ⟨clippedTest hT g,clip_limit hS ha hT hg hu'.tendsto_atTop hb,
    clip_limit hS ha hT hg hv'.tendsto_atTop hb⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Spin
end
