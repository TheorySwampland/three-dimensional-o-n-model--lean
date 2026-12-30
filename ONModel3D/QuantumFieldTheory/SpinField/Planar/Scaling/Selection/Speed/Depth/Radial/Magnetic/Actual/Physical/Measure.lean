module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Physical.Detector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Pin.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Forward.Detector

/-! Choose one inverse calibrated by the actual finite detector.
Its limiting pin is normalized by the stationary response. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Physical

open Filter Finset MeasureTheory Reference
open Meet.Reading (Hilbert positive)
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Chain.Scale.Report.Gain
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Spin (Stage Reads Admissible)
open Chain.Scale.Report.Gain.Carrier.Spin.Run (Measurement Entry Recorded Active chain)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open NonGaussian (betaChi)
open scoped Classical

local notation "Ω" => SpinConfiguration 2
open Chain.Scale.Report.Gain.Carrier.Spin.Run (Available Matched Moments)
open Chain.Scale.Report.Gain.Carrier.Spin.Sweep (Trends padded)
open Chain.Scale.Report.Gain.Carrier.Recursion (Moving)
open Real (exp log)

variable {A I : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    [Fintype I] {m : ℕ} {ν : ProbabilityMeasure Ω} {U : Channel (width m) A}
    {β : Group3 →* Equiv.Perm A} {q : ℕ → Letters A} {Y : Measurement I ν U β q}
variable {ι : Type} {l : Filter ℕ} {G : Filter ι} {a K : ι → ℕ} {B d D r : ℝ}
    {e : ∀ s, Record I q (a s)} {h : ∀ s j S x, 0 < entries (chain q (a s) j) S x}
variable [G.NeBot] {M₀ : ℕ → (I → ℝ) →L[ℝ] I → ℝ} {v : Letters A}
    {L₀ : ℕ → (I → ℝ) →ₗ[ℝ] Hilbert v}
    (g : Bundle Y l G a K e B d D r)
    (u : Trends G K (fun s => (e s).data.history) M₀ L₀)
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {N L : ℕ} {S : ι → ℕ} {κ ε η C ω : ℝ}
    {hc : Meet.Mixing.Interior U} {hκ : 0 < κ} {hq : ∀ s j, Lower (chain q (a s) j) κ}
    {E : Detector A X} {hN : E.sites ⊆ box N} {hs : ∀ s, N ≤ S s}
    {hfix : U.push v = v} {hv : Homogeneous v}

def Pinnable (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (M : ℕ → (I → ℝ) →L[ℝ] I → ℝ) : Prop :=
  ∀ {ι : Type} {G : Filter ι} {K : ι → ℕ} {c C : ℝ}
    {V : ι → ℤ → ℕ → (I → ℝ) →L[ℝ] I → ℝ}, 0 < c → Moving G K V M c C →
    Nonempty (Pin.Window G K V X)

include g u in
theorem Bundle.measure [FiniteDimensional ℝ X] (hpin : Pinnable X M₀)
    (hB : Sensor.Bounds ν η L 2 m ω d C) (hC : 0 < C) (hω : 0 < ω)
    (hD : 0 < D) (hr : r ∈ Set.Ioo (0:ℝ) 1) (hd : 0 < d)
    (ho : (0:Site) ∉ U.cell) (hm : 0 < m) (hε : ε ≤ η) (hp : Lower v κ)
    (hh : ∀ s j, Homogeneous (chain q (a s) j))
    (hn : ∀ᶠ s in G, K s+2*N+4 ≤ S s)
    (hw : Interior.Windows G ν hc (fun s => chain q (a s)) κ ε L K)
    (hsep : Sensor.Absolute hfix hv E hN L₀ →
      Sensor.Separates M₀ (Sensor.panel hfix hv E hN L₀)) :
    ∃ w : Pin.Window G K (fun s => padded (K s) (e s).data.history.M M₀) X,
      (∀ x, w.pin x = ∑' j, M₀ j (w.pin x)) ∧
      (∀ x, Sensor.law (Sensor.panel hfix hv E hN L₀) (w.pin x) = x) ∧
      ∀ᶠ s in G, Forward.Calibrated (K s) (K s)
        (Forward.detector hc hκ (hq s) (hs s) E hN (K s)) (e s).data.history.L (w.solve s) := by
  have hc' := neg_pos.mpr (Real.log_neg hr.1 hr.2)
  have hm₀ := g.moving u (fun s j => positive (hq s j) hκ) hD hr
  obtain ⟨d₀⟩ := hpin hc' hm₀
  obtain ⟨hk,ha⟩ := g.sensor u (hfix := hfix) (hv := hv) (hκ := hκ) (hq := hq) (hs := hs)
    (hN := hN) hB hC hD hr hd ho hm hε hp hh hn hw
  obtain ⟨w,_,_,hl,he⟩ := d₀.measured hc' hm₀ (lt_min hω hc') hk (hsep ha)
  exact ⟨w,w.fixed hc' hm₀,hl,he.mono fun _ h => Forward.calibrated _ _ _ _ _ _ le_rfl h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Physical
