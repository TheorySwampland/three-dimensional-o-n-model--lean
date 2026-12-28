module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Latitude
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Test

/-! Entrance to the global experiment using the actual pressure
family and a single latitude law. One can either reuse a source
with this very experiment or compare its pressure on the stationary
realization only. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Readout

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Geometry UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.ArcLoop
open Critical NonGaussian
open Selection.Speed (spacing)
open Potential (cutoff cutoff_range)
open Potential (Contact Reads Delay Trace Shoulder)
open Ratio (radius)
open Potential (Source)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {I : Set ℝ} {F : Finset Sweep.Site → ℝ} {M q f : ℝ} {P : FieldLaw 2}
    {V : ℕ → ℝ → ℝ → ℝ} {t b : ℕ → ℝ} {η : ℝ × ℝ → ℝ} {D : Delay}
    {U : ℝ → ℝ → ℝ} {τ : Band.Response} {δ m : FieldLaw 2 → ℝ}
    {W : ℕ → ℝ → ℝ} {B C : ℝ → ℝ}
    (H : Readout ν S p F I) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hs : StripEntropy F M) (hc : IsCompact I)
    (hP : P ∈ fixed (clusterLaws ν S p) (Orbit.timeAct p))
    (ht : Tendsto t atTop atTop)
    (hl : Tendsto (fun j => Scaling.law ν S (probeUnit ν S p) (spacing (t j))) atTop (𝓝 P))
    (hw : Weight η) (hn : 0 ≤ η) (ha : tsupport η ⊆ patch)
    (hi : MapsTo radius (tsupport η) I)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {x y : Ω → ℝ} {R : ℝ}

include hP ha in
theorem of_source (Q : Source ν S p δ V) (hW : LabelAverage V W μ x y R)
    (hQ : Q.experiment =
      (H.family hν hS hp hs hc (supported hw hn hi hc.measurableSet)).experiment hν hS hp)
    (he : Expansion η U f) (hm : ∀ᶠ T in atTop, Band.Variation η U τ T)
    (hu : Tube (Band.coarse (H.measure ht hl) η U τ) (Band.entry (H.measure ht hl) η τ) B C) :
    Nonempty (Experiment (Scaling.law ν S (probeUnit ν S p) ∘ spacing) W P f) := by
  obtain ⟨m,hinc,hv,_⟩ := Q.intrinsic hν hS hp
  obtain ⟨σ,_,hσ,_,hC⟩ := Q.column t P hP.1 ht hl
  have hz : Potential.speed (Orbit.timeAct p) δ P = fun _ => 0 := by
    funext s
    rw [Potential.speed,(hinc.fixed_subset_equality hP).2 s,mul_zero]
  rw [hQ,hz] at hC
  have hr : Reads V (t ∘ σ) (fun _ => m P) := by
    have h₀ : Reads V t (fun s => m (Orbit.timeAct p s P)) := hv t P hP.1 ht hl
    simpa only [hP.2] using h₀.comp hσ
  exact H.experiment hν hS hp hs hc hP ht hl hw hn ha hi
    (hC.reports hP.1 Q.measurable (constant_trace _) hr) (hv.angular hinc hW) he hm hu

include hP ha in
theorem of_costs (Q : Source ν S p δ V) (hW : LabelAverage V W μ x y R)
    (hb : Tendsto b atTop (𝓝[>] (0:ℝ)))
    (h : ∀ T > (0:ℝ), ∀ n, ∃ w : Costs F (distribution hw hn) t T n,
      Nonempty (Potential.Pressure.Loop
        ((H.truncation hν hS hp hs hc (supported hw hn hi hc.measurableSet) w).pressure
          hν hS hp ht hl) (shoulder hw hn ha) V b t (fun _ => 0)))
    (he : Expansion η U f) (hm : ∀ᶠ T in atTop, Band.Variation η U τ T)
    (hu : Tube (Band.coarse (H.measure ht hl) η U τ) (Band.entry (H.measure ht hl) η τ) B C) :
    Nonempty (Experiment (Scaling.law ν S (probeUnit ν S p) ∘ spacing) W P f) := by
  obtain ⟨m,hinc,hv,_⟩ := Q.intrinsic hν hS hp
  have hr : Reads V t (fun _ => m P) := by
    have h₀ : Reads V t (fun s => m (Orbit.timeAct p s P)) := hv t P hP.1 ht hl
    simpa only [hP.2] using h₀
  have hh := H.report_of_loop hν hS hp hs hc hP.1 (supported hw hn hi hc.measurableSet)
    ht hl Q.measurable hr hb h
  exact H.experiment hν hS hp hs hc hP ht hl hw hn ha hi hh
    (hv.angular hinc hW) he hm hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Readout
end
