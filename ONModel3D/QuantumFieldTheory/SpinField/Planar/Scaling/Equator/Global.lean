module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Error
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Experiment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Flux
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Velocity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Trace.Energy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Curvature
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse

/-!
# The global angular argument on every magnetic cluster law

Use one probe trajectory throughout. A finite-arm pulse and transport
at fixed aperture provide the crossings. Spectral equality applies on
the quiet limiting orbits, while the signed correction and propagation
control each actual visit near the fixed fields.

The resulting common potential and square-integrable speed precede
selection. Dilation exponents are attached to the individual laws.
-/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator

open Filter Set
open scoped Topology

open Critical MeasureTheory NonGaussian Orbit
open Selection.Speed (spacing)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {m δ D A : FieldLaw 2 → ℝ} {r : ℝ}
  {V : ℕ → ℝ → ℝ → ℝ} {F : ℝ × ℝ → ℝ} {G L : ℝ → ℝ → ℝ} {X b : ℝ → ℝ}
  {z c C B K H J t₀ W : ℝ} {O : Set (FieldLaw 2)}

/-- The lattice entrance for the global argument. Neither a common
field dimension nor a choice of a unique cluster is required. The
pulse bounds and the angular table share the same two time labels. -/
theorem probe_global_of_pulse {Ω : Type*} [MeasurableSpace Ω]
    {ρ : Measure Ω} [IsProbabilityMeasure ρ] {x y : Ω → ℝ} {R : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hi : Increment (clusterLaws ν S p) (timeAct p) m δ)
    (hv : PairLimit (law ν S (probeUnit ν S p) ∘ spacing) (clusterLaws ν S p)
      (timeAct p) m V)
    (hu : UpperSemicontinuousOn m (clusterLaws ν S p))
    (ha : LabelAverage V (Window.table F z) ρ x y R)
    (hs : Window.Secant F G z c C) (hc : 0 < c)
    (hl : Window.Pulse.Lattice L X B K H J)
    (hK : 0 ≤ K) (hH : 0 < H) (hJ : 0 < J) (hg : Window.Pulse.Average L X G ρ x y)
    (axis : Law.Axis (clusterLaws ν S p) (timeAct p) δ D r)
    (hA : ContinuousOn A (clusterLaws ν S p))
    (hz : ∀ P ∈ clusterLaws ν S p, A P = 0 ↔ ∀ t, timeAct p t P = P)
    (ht : ∀ P ∈ equality (clusterLaws ν S p) (timeAct p) δ,
      Nonempty (Law.Trace.Profile (fun t => A (timeAct p t P))))
    (hO : ∀ P ∈ fixed (clusterLaws ν S p) (timeAct p), O ∈ 𝓝 P)
    {E : Peak.Correction (law ν S (probeUnit ν S p) ∘ spacing)
      (fixed (clusterLaws ν S p) (timeAct p)) O m b t₀}
    (hβ : E.β < 1)
    (w : Peak.Propagation (law ν S (probeUnit ν S p) ∘ spacing)
      (fixed (clusterLaws ν S p) (timeAct p)) b t₀ E.β E.ν)
    (he : Peak.StepLimit E (Peak.fraction w.gain) W) (hW : 0 < W) :
    Global (clusterLaws ν S p) (timeAct p) m b t₀ := by
  have h := probe_trajectory hν hS hp
  obtain ⟨P, hP⟩ := h.nonempty
  obtain ⟨t, htime, hY⟩ := (h.mem P).mp hP
  obtain ⟨_, hlim⟩ := hv.angular hi ha
  obtain ⟨q, hq, _⟩ := hlim t P hP htime hY 0
  obtain ⟨a, hpos, hbound⟩ := hl.liminf hK hH hJ ha.support hg hs htime hq
  have hfixed := Law.probe_equality hν hS hp hi hu axis hA hz ht
  exact probe_global hν hS hp hi hv ha hs hc hpos.le Window.Pulse.exponent_pos hbound
    hfixed.subset hO hβ w he hW

variable {f : FieldLaw 2 → ℝ} {B₀ ν₀ : ℝ}

/-- Use the extracted contact columns, the positive-axis spectrum
and the curvature chart on the original probe trajectory. The pressure
constant is first identified on the fixed fields only. Its value then
controls both the full cluster set and all late angular measurements. -/
theorem probe_global_of_source {Ω : Type*} [MeasurableSpace Ω]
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
    (hb : Peak.Curvature.Signal (law ν S (probeUnit ν S p) ∘ spacing)
      (fixed (clusterLaws ν S p) (timeAct p)) b t₀ B₀)
    (q : Peak.Propagation (law ν S (probeUnit ν S p) ∘ spacing)
      (fixed (clusterLaws ν S p) (timeAct p)) b t₀ a.β ν₀)
    {I : Peak.Curvature.Identity (a.correction w hb (Peak.Curvature.probe_shift hν hS hp) h₀) w a.γ}
    (hphys : Peak.Curvature.Physical I (Peak.fraction q.gain) W) (hW : 0 < W) :
    ∃ m, Increment (clusterLaws ν S p) (timeAct p) m δ ∧
      PairLimit (law ν S (probeUnit ν S p) ∘ spacing) (clusterLaws ν S p) (timeAct p) m V ∧
      Global (clusterLaws ν S p) (timeAct p) m b t₀ ∧
      ∃ v : ℝ, (∀ P ∈ clusterLaws ν S p, m P = -f P ∧ m P = v) ∧
        Tendsto (Function.uncurry (Window.table F z)) (atTop.curry atTop) (𝓝 v) := by
  obtain ⟨m, hi, hv, hu⟩ := hinput.intrinsic hν hS hp
  obtain ⟨U, hU⟩ := (clusterLaws_compact hν hS hp).bddAbove_image hA
  have ht' : ∀ P ∈ equality (clusterLaws ν S p) (timeAct p) δ,
      Nonempty (Law.Trace.Profile (fun t => A (timeAct p t P))) := by
    intro P hP
    obtain ⟨a⟩ := ht P hP
    exact ⟨a.profile (B := U) fun t => hU ⟨_, hi.invariant P hP.1 t, rfl⟩⟩
  have hmatch : EqOn m (-f) (fixed (clusterLaws ν S p) (timeAct p)) := by
    intro P hP
    obtain ⟨e⟩ := hloop P hP
    exact e.identify (f := f) (hv.angular hi ha) hP
  let E := a.correction w hb (Peak.Curvature.probe_shift hν hS hp) h₀
  have hstep : Peak.StepLimit (Loop.correction E hmatch) (Peak.fraction q.gain) W :=
    hphys.stepLimit
  have hglobal := probe_global_of_pulse hν hS hp hi hv hu ha hs hc hl hK hH hJ hg axis
    hA hz ht' hO (E := Loop.correction E hmatch) hβ q hstep hW
  obtain ⟨v, hval⟩ := hglobal.constant
  exact ⟨m, hi, hv, hglobal, v, fun P hP => ⟨hmatch (hglobal.stationary ▸ hP), hval P hP⟩,
    hglobal.angular_limit (probe_trajectory hν hS hp) hv hinput.order hval ha⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator
