module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Quiet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Probe

/-! The lattice shear and sparse heat experiment supplies the equality
step of the global argument. The common angular potential then puts
every cluster in that equality set, giving the integer Ward test. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Trial.Tracks

open Critical Collision NonGaussian Orbit Filter MeasureTheory Set
open Selection.Speed (spacing)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {m δ A : FieldLaw 2 → ℝ}
    {t : Trial} {b : ℝ → ℝ} {t₀ : ℝ}
    (h : t.Tracks ν S p A) (hw : t.Tests ν S p mesh) (hs : t.Sparse)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hi : Increment (clusterLaws ν S p) (timeAct p) m δ)
    (ha : ∀ P ∈ Equator.equality (clusterLaws ν S p) (timeAct p) δ,
      Nonempty (Law.Trace.AxisSpectrum (fun u => A (timeAct p u P))))

include h hw hs hν hS hp hi ha

theorem measured_of_constant (hc : ∃ q : ℝ, ∀ P ∈ clusterLaws ν S p, m P = q) :
    Rigid.Measured ν S p := by
  apply hw.measured hν hS hp
  apply h.heat_zero hν hS hp
  intro P hP
  obtain ⟨q, hq⟩ := hc
  have ht := hi.equality_of_constant hP (q := q) fun u => hq _ (hi.invariant P hP u)
  obtain ⟨a⟩ := ha P ht
  exact h.zero hw hs hν hS hp hP a

variable {V : ℕ → ℝ → ℝ → ℝ} {F : ℝ × ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    {z c C D γ H : ℝ} {O : Set (FieldLaw 2)}

/-- The only axis spectrum is that of the trace on equality orbits.
No rigidity of the magnetic two-point spectrum is required. -/
theorem global_of_secant {Ω : Type*} [MeasurableSpace Ω]
    {ρ : Measure Ω} [IsProbabilityMeasure ρ] {x y : Ω → ℝ} {R : ℝ}
    (hv : PairLimit (law ν S (probeUnit ν S p) ∘ spacing) (clusterLaws ν S p)
      (timeAct p) m V)
    (hl : LabelAverage V (Window.table F z) ρ x y R)
    (hc : Window.Secant F G z c C) (hc' : 0 < c) (hD : 0 ≤ D) (hγ : 0 < γ)
    (hg : ∀ᶠ v in 𝓝[>] (0 : ℝ), IsBoundedUnder (· ≥ ·) atTop (G v) ∧
      -(D * v ^ γ) ≤ liminf (G v) atTop)
    (hO : ∀ P ∈ Equator.fixed (clusterLaws ν S p) (timeAct p), O ∈ 𝓝 P)
    {E : Peak.Correction (law ν S (probeUnit ν S p) ∘ spacing)
      (Equator.fixed (clusterLaws ν S p) (timeAct p)) O m b t₀}
    (hβ : E.β < 1)
    (w : Peak.Propagation (law ν S (probeUnit ν S p) ∘ spacing)
      (Equator.fixed (clusterLaws ν S p) (timeAct p)) b t₀ E.β E.ν)
    (he : Peak.StepLimit E (Peak.fraction w.gain) H) (hH : 0 < H) :
    Global (clusterLaws ν S p) (timeAct p) m b t₀ ∧ Rigid.Measured ν S p := by
  have hf := (h.equality hw hs hν hS hp hi ha).subset
  have hglobal := probe_global hν hS hp hi hv hl hc hc' hD hγ hg hf hO hβ w he hH
  exact ⟨hglobal, h.measured_of_constant hw hs hν hS hp hi ha hglobal.constant⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Trial.Tracks
