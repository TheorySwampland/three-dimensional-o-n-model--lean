module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Cross

/-! Single-mirror detection and propagation for the same physical
component. Fixed-field readings of the three separate components
suffice for any selection, even when the selector varies in time. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Detection

open Critical NonGaussian MeasureTheory Filter Set
open Stress.Fixed
open Equator.Peak Equator.Peak.Curvature
open Equator.Peak.Wall (Template AtFixed AtPeak AtStep initial)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X : Type*} [TopologicalSpace X]
    {Y : ℝ → X} {F O : Set X} {m : X → ℝ} {b : ℝ → ℝ} {t₀ B γ : ℝ}
    {T : Template b} {w : Cutoff} {E : Correction Y F O m b t₀}
    {I : Identity E w γ}

theorem signal (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hf : AtFixed ν T Y F) (hb : ∀ s ≥ t₀, 0 ≤ b s) (hB : ∀ s ≥ t₀, b s ≤ B) :
    Signal Y F b t₀ B :=
  hf.signal (Shell.detects hν ht) hb hB

/-- One power-eight transfer is shared by propagation and the step estimate. -/
theorem inputs (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (q : AtPeak ν T Y F t₀ E.β E.ν) (hs : AtStep ν T I) :
    ∃ p : Propagation Y F b t₀ E.β E.ν, ∃ W : ℝ, 0 < W ∧
      Physical I (fraction p.gain) W ∧ StepLimit E (fraction p.gain) W := by
  obtain ⟨C, hc, he⟩ := Shell.transfers hν ht (show (0 : ℝ) ≤ 8 by norm_num)
  let D : Wall.Transfer ν := ⟨C, hc, he⟩
  let p := q.propagation D
  have h := hs.physical D (fraction_pos p.gain_pos)
  exact ⟨p, Wall.comparison D T (fraction p.gain), Wall.comparison_pos D T _, h, h.stepLimit⟩

theorem fixed_of_components {V : ℝ → Fin 3 → Observable} (hc : ∀ t, ∃ i, T.X t = V t i)
    (hw : ∀ t : ℕ → ℝ, Tendsto t atTop atTop → ∀ P ∈ F, Tendsto (Y ∘ t) atTop (𝓝 P) →
      ∀ u ∈ Ioo (0 : ℝ) 1, ∀ j, ∃ C, ∀ᶠ i in atTop,
        prediction (V (t i) j) (initial u (t i)) ≤ C)
    (hm : ∀ t : ℕ → ℝ, Tendsto t atTop atTop → ∀ P ∈ F, Tendsto (Y ∘ t) atTop (𝓝 P) →
      ∀ u ∈ Ioo (0 : ℝ) 1, ∀ j,
        Tendsto (fun i => Shell.mirror ν (V (t i) j) (initial u (t i))) atTop (𝓝 0)) :
    AtFixed ν T Y F := by
  constructor
  · intro t h P hp hY u hu
    choose C hC using hw t h P hp hY u hu
    refine ⟨∑ j, |C j|, ?_⟩
    filter_upwards [eventually_all.mpr hC] with i hi
    obtain ⟨j, hj⟩ := hc (t i)
    rw [hj]
    exact (hi j).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun j => |C j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)))
  · intro t h P hp hY u hu
    have hlim := tendsto_finsetSum Finset.univ fun j _ => hm t h P hp hY u hu j
    rw [Finset.sum_const_zero] at hlim
    refine squeeze_zero (fun _ => Shell.mirror_nonneg ..) (fun i => ?_) hlim
    obtain ⟨j, hj⟩ := hc (t i)
    rw [hj]
    exact Finset.single_le_sum (f := fun j => Shell.mirror ν (V (t i) j) (initial u (t i)))
      (fun _ _ => Shell.mirror_nonneg ..) (Finset.mem_univ j)

/-- The measured divergence gives the unnormalized fixed-field limit. -/
theorem of_vector (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    {U : ℝ → Discrete.Raw} {T : Template (Discrete.signal U)}
    (hc : ∀ t, ∃ i, T.X t = Discrete.vector (Speed.spacing t) (U t) i)
    (hB : ∀ t ≥ t₀, Discrete.signal U t ≤ B)
    (hw : ∀ t : ℕ → ℝ, Tendsto t atTop atTop → ∀ P ∈ F, Tendsto (Y ∘ t) atTop (𝓝 P) →
      ∀ u ∈ Ioo (0 : ℝ) 1, ∀ j, ∃ C, ∀ᶠ i in atTop,
        prediction (Discrete.vector (Speed.spacing (t i)) (U (t i)) j) (initial u (t i)) ≤ C)
    (hm : ∀ t : ℕ → ℝ, Tendsto t atTop atTop → ∀ P ∈ F, Tendsto (Y ∘ t) atTop (𝓝 P) →
      ∀ u ∈ Ioo (0 : ℝ) 1, ∀ j,
        Tendsto (fun i => Shell.mirror ν (Discrete.vector (Speed.spacing (t i)) (U (t i)) j)
          (initial u (t i))) atTop (𝓝 0)) :
    AtFixed ν T Y F ∧ Signal Y F (Discrete.signal U) t₀ B := by
  have hf := fixed_of_components (V := fun t => Discrete.vector (Speed.spacing t) (U t)) hc hw hm
  exact ⟨hf, signal hν ht hf (fun s _ => Discrete.signal_nonneg U s) hB⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Detection
