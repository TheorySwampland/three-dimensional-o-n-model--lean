module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Match
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Band.Experiment

/-! A single latitude distribution suffices for the complete loop.
The raw pressure contacts need only be compared on the stationary
realization itself. No rate in the limiting angular resolution, or
family of tests concentrating at individual radii, is required. -/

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

include hP ha in
theorem latitude (hrep :
    ((H.family hν hS hp hs hc (supported hw hn hi hc.measurableSet)).experiment hν hS hp).Reports
      D P (fun _ => q) (fun _ => 0))
    (he : Expansion η U f) (hm : ∀ᶠ T in atTop, Band.Variation η U τ T) :
    LatitudeLimit η (Band.coarse (H.measure ht hl) η U τ) (Band.entry (H.measure ht hl) η τ)
      (fun T s => q + U T s) := by
  have hv : Tendsto (fun n => ∫ z, (H.measure ht hl).vacuum η n z) atTop (𝓝 (2*q)) :=
    H.vacuum hν hS hp hs hc hP hw hn hi hrep
  obtain ⟨_,_,_,hd⟩ := he
  filter_upwards [hd,hm] with T hT hm'
  exact (Band.of_vacuum (H.measure ht hl) hs hv hw ha hi hT.2.1 hm').comp
    (tendsto_pow_atTop_atTop_of_one_lt Nat.one_lt_two)

include hP ha in
theorem experiment (hrep :
    ((H.family hν hS hp hs hc (supported hw hn hi hc.measurableSet)).experiment hν hS hp).Reports
      D P (fun _ => m P) (fun _ => 0))
    (hW : AngularLimit (Scaling.law ν S (probeUnit ν S p) ∘ spacing)
      (clusterLaws ν S p) (Orbit.timeAct p) m W)
    (he : Expansion η U f) (hm : ∀ᶠ T in atTop, Band.Variation η U τ T)
    (hu : Tube (Band.coarse (H.measure ht hl) η U τ) (Band.entry (H.measure ht hl) η τ) B C) :
    Nonempty (Experiment (Scaling.law ν S (probeUnit ν S p) ∘ spacing) W P f) := by
  have hb := H.latitude hν hS hp hs hc hP ht hl hw hn ha hi hrep he hm
  obtain ⟨R,hR⟩ := hW
  obtain ⟨a,hq,hlo,hhi⟩ := hR t P hP.1 ht hl 0
  rw [hP.2] at hlo hhi
  have hq' : Window.ReadingLimit W t 0 (m P) := (le_antisymm hhi hlo) ▸ hq
  exact ⟨⟨t,m P,η,_,_,_,_,_,ht,hl,hq',hw,hu,hb,he⟩⟩

include hP ha in
theorem identify (hrep :
    ((H.family hν hS hp hs hc (supported hw hn hi hc.measurableSet)).experiment hν hS hp).Reports
      D P (fun _ => q) (fun _ => 0))
    (he : Expansion η U f) (hm : ∀ᶠ T in atTop, Band.Variation η U τ T)
    (hu : Tube (Band.coarse (H.measure ht hl) η U τ) (Band.entry (H.measure ht hl) η τ) B C) :
    q = -f :=
  hu.value hw (H.latitude hν hS hp hs hc hP ht hl hw hn ha hi hrep he hm) (he.add_const hw q)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Readout
end
