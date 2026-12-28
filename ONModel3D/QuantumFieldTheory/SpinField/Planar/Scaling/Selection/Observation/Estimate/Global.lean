module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Detection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global

/-! The same microscopic divergence at fixed fields, at peaks and at
the corrected step produces the wall signal of the angular argument. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Detection

open Equator
open Filter Set
open scoped Topology

open Critical MeasureTheory NonGaussian Orbit
open Selection.Speed (spacing)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {m δ D A : FieldLaw 2 → ℝ} {r : ℝ}
  {V : ℕ → ℝ → ℝ → ℝ} {F : ℝ × ℝ → ℝ} {G L : ℝ → ℝ → ℝ} {X b : ℝ → ℝ}
  {z c C B K H J t₀ W : ℝ} {O : Set (FieldLaw 2)}


variable {f : FieldLaw 2 → ℝ} {B₀ ν₀ : ℝ} {U : ℝ → Discrete.Raw}

theorem global_of_source {Ω : Type*} [MeasurableSpace Ω]
    {ρ : Measure Ω} [IsProbabilityMeasure ρ] {x y : Ω → ℝ} {R : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hinput : Potential.Source ν S p δ V)
    (ha : LabelAverage V (Window.table F z) ρ x y R)
    (hs : Window.Secant F G z c C) (hc : 0 < c)
    (hl : Window.Pulse.Lattice L X B K H J)
    (hK : 0 ≤ K) (hH : 0 < H) (hJ : 0 < J) (hg : Window.Pulse.Average L X G ρ x y)
    (axis : Law.Axis (clusterLaws ν S p) (timeAct p) δ D r)
    (hA : ContinuousOn A (clusterLaws ν S p))
    (hz : ∀ P ∈ clusterLaws ν S p, A P = 0 ↔ ∀ t, timeAct p t P = P)
    (ht : ∀ P ∈ equality (clusterLaws ν S p) (timeAct p) δ,
      Nonempty (Law.Trace.AxisSpectrum (fun t => A (timeAct p t P))))
    (hO : ∀ P ∈ fixed (clusterLaws ν S p) (timeAct p), O ∈ 𝓝 P)
    (hloop : ∀ P ∈ fixed (clusterLaws ν S p) (timeAct p),
      Nonempty (Loop.Experiment (law ν S (probeUnit ν S p) ∘ spacing) (Window.table F z) P (f P)))
    (a : Peak.Curvature.Chart (law ν S (probeUnit ν S p) ∘ spacing)
      (fixed (clusterLaws ν S p) (timeAct p)) O (-f))
    (hβ : a.β < 1) (w : Peak.Curvature.Cutoff) (h₀ : 0 < ν₀)
    (htwist : Current.BoundedTwist) {T : Peak.Wall.Template (Discrete.signal U)}
    (hB : ∀ t ≥ t₀, Discrete.signal U t ≤ B₀)
    (hf : Peak.Wall.AtFixed ν T (law ν S (probeUnit ν S p) ∘ spacing)
      (fixed (clusterLaws ν S p) (timeAct p)))
    (q : Peak.Wall.AtPeak ν T (law ν S (probeUnit ν S p) ∘ spacing)
      (fixed (clusterLaws ν S p) (timeAct p)) t₀ a.β ν₀)
    {I : Peak.Curvature.Identity (a.correction w (signal hν htwist hf
      (fun t _ => Discrete.signal_nonneg U t) hB) (Peak.Curvature.probe_shift hν hS hp) h₀) w a.γ}
    (hstep : Peak.Wall.AtStep ν T I) :
    ∃ m, Increment (clusterLaws ν S p) (timeAct p) m δ ∧
      PairLimit (law ν S (probeUnit ν S p) ∘ spacing) (clusterLaws ν S p) (timeAct p) m V ∧
      Global (clusterLaws ν S p) (timeAct p) m (Discrete.signal U) t₀ ∧
      ∃ v : ℝ, (∀ P ∈ clusterLaws ν S p, m P = -f P ∧ m P = v) ∧
        Tendsto (Function.uncurry (Window.table F z)) (atTop.curry atTop) (𝓝 v) := by
  obtain ⟨q', W, hW, hphys, -⟩ := inputs hν htwist q hstep
  exact Equator.probe_global_of_source hν hS hp hinput ha hs hc hl hK hH hJ hg axis hA hz ht
    hO hloop a hβ w h₀ (signal hν htwist hf (fun t _ => Discrete.signal_nonneg U t) hB)
    q' hphys hW

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Detection
