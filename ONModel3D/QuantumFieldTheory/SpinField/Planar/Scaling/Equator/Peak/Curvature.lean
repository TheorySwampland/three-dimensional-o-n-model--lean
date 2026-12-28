module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Curvature.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Curvature.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop

/-! Curvature readings on the actual probe trajectory. The same two
cutoffs are used for the correction and the one-step exchange. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Curvature

open Filter Set MeasureTheory Critical NonGaussian Orbit
open Selection.Speed (spacing)
open scoped Topology

/-- The signed loop identifies the finite part needed in `Chart.finite`. -/
theorem HasPart.of_loop {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    {V : ℝ → ℕ → Ω → ℝ} {r E sphere : ℝ → ℝ} {m f : ℝ}
    (h : HasPart sphere f) (hl : Loop ρ V r E m f) : HasPart sphere (-m) := by
  rwa [hl.value, neg_neg]

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}

theorem probe_shift (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0) :
    FixedShift (law ν S (probeUnit ν S p) ∘ spacing)
      (fixed (clusterLaws ν S p) (timeAct p)) := by
  intro t ht P hP hY u d hu
  have h := tendsto_timeAct hν hS hp ht hY hu
  rw [hP.2 d] at h
  exact h

variable {m δ : FieldLaw 2 → ℝ} {V : ℕ → ℝ → ℝ → ℝ} {F : ℝ × ℝ → ℝ}
  {G : ℝ → ℝ → ℝ} {b : ℝ → ℝ} {z c C A γ t₀ B ν₀ W : ℝ} {O : Set (FieldLaw 2)}

/-- In the lattice entrance to the global argument the bounded potential
and the normalized signed limit can both be supplied at fixed curvature.
The proof uses convergence of all shifted probe laws at a fixed field. -/
theorem Physical.probe {Ω : Type*} [MeasurableSpace Ω]
    {ρ : Measure Ω} [IsProbabilityMeasure ρ] {x y : Ω → ℝ} {R : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hi : Equator.Increment (clusterLaws ν S p) (timeAct p) m δ)
    (hv : PairLimit (law ν S (probeUnit ν S p) ∘ spacing) (clusterLaws ν S p)
      (timeAct p) m V)
    (ha : LabelAverage V (Window.table F z) ρ x y R)
    (hs : Window.Secant F G z c C) (hc : 0 < c) (hA : 0 ≤ A) (hγ : 0 < γ)
    (hl : ∀ᶠ v in 𝓝[>] (0 : ℝ), IsBoundedUnder (· ≥ ·) atTop (G v) ∧
      -(A * v ^ γ) ≤ liminf (G v) atTop)
    (hf : equality (clusterLaws ν S p) (timeAct p) δ ⊆ fixed (clusterLaws ν S p) (timeAct p))
    (hO : ∀ P ∈ fixed (clusterLaws ν S p) (timeAct p), O ∈ 𝓝 P)
    (a : Chart (law ν S (probeUnit ν S p) ∘ spacing)
      (fixed (clusterLaws ν S p) (timeAct p)) O m)
    (hβ : a.β < 1) (w : Cutoff) (h₀ : 0 < ν₀)
    (hb : Signal (law ν S (probeUnit ν S p) ∘ spacing)
      (fixed (clusterLaws ν S p) (timeAct p)) b t₀ B)
    (q : Propagation (law ν S (probeUnit ν S p) ∘ spacing)
      (fixed (clusterLaws ν S p) (timeAct p)) b t₀ a.β ν₀)
    {H : Identity (a.correction w hb (probe_shift hν hS hp) h₀) w a.γ}
    (h : Physical H (fraction q.gain) W) (hW : 0 < W) :
    Global (clusterLaws ν S p) (timeAct p) m b t₀ :=
  probe_global hν hS hp hi hv ha hs hc hA hγ hl hf hO
    (E := a.correction w hb (probe_shift hν hS hp) h₀) hβ q h.stepLimit hW

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Curvature
