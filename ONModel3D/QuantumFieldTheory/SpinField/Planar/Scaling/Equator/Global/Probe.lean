module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Connected
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Secant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak

/-! Apply the global argument to the real probe-normalized lattice
laws. The correction is needed only near the fixed fields and the
two peak estimates are given along sequences approaching those fields. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator

open Filter Set
open scoped Topology

open Critical Critical.Interaction MeasureTheory NonGaussian Orbit
open Selection.Speed (spacing)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {m δ : FieldLaw 2 → ℝ} {V : ℕ → ℝ → ℝ → ℝ} {F : ℝ × ℝ → ℝ} {G : ℝ → ℝ → ℝ}
  {b : ℝ → ℝ} {z c C A γ t₀ H : ℝ} {O : Set (FieldLaw 2)}

/-- The real-time field, the angular limit, all corrected steps and
the final compact cluster set use one probe and one raw field. -/
theorem probe_global {Ω : Type*} [MeasurableSpace Ω]
    {ρ : Measure Ω} [IsProbabilityMeasure ρ] {x y : Ω → ℝ} {R : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hi : Increment (clusterLaws ν S p) (timeAct p) m δ)
    (hv : PairLimit (law ν S (probeUnit ν S p) ∘ spacing) (clusterLaws ν S p)
      (timeAct p) m V)
    (ha : LabelAverage V (Window.table F z) ρ x y R)
    (hs : Window.Secant F G z c C) (hc : 0 < c) (hA : 0 ≤ A) (hγ : 0 < γ)
    (hl : ∀ᶠ v in 𝓝[>] (0 : ℝ), IsBoundedUnder (· ≥ ·) atTop (G v) ∧
      -(A * v ^ γ) ≤ liminf (G v) atTop)
    (hf : equality (clusterLaws ν S p) (timeAct p) δ ⊆ fixed (clusterLaws ν S p) (timeAct p))
    (hO : ∀ P ∈ fixed (clusterLaws ν S p) (timeAct p), O ∈ 𝓝 P)
    {E : Peak.Correction (law ν S (probeUnit ν S p) ∘ spacing)
      (fixed (clusterLaws ν S p) (timeAct p)) O m b t₀}
    (hβ : E.β < 1)
    (w : Peak.Propagation (law ν S (probeUnit ν S p) ∘ spacing)
      (fixed (clusterLaws ν S p) (timeAct p)) b t₀ E.β E.ν)
    (he : Peak.StepLimit E (Peak.fraction w.gain) H) (hH : 0 < H) :
    Global (clusterLaws ν S p) (timeAct p) m b t₀ := by
  obtain ⟨U, hu, hfU, _, E', _, _, _, hstep⟩ :=
    he.probe hν hS hp (Law.fixed_compact hν hS hp) hO hβ w hH
  exact hv.global_of_secant ha (probe_trajectory hν hS hp) hi hs hc hA hγ hl hf
    (fun _ hP => hu.mem_nhds (hfU hP)) hstep

/-- No exponent common to different laws has been chosen. -/
theorem Global.scales (h : Global (clusterLaws ν S p) (timeAct p) m b t₀)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    {P : FieldLaw 2} (hP : P ∈ clusterLaws ν S p) :
    Scales P (Law.dimension p P) :=
  (Law.scales_iff hν hS hp (h.stationary ▸ hP)).mpr rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator
