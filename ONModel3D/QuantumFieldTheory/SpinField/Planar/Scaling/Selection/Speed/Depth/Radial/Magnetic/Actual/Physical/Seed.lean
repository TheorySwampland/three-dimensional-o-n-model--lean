module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Physical.Measure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Run.Produce

/-! The physical chain yields a single calibrated solver, with its
stationary columns and normalization at every fixed time. -/

@[expose] public section
noncomputable section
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
open Critical
open Selection.Letter.Packet.Field (Model)
open Chain.Scale.Report.Gain.Carrier.Contact (model_positive)
open Chain.Scale.Report.Gain.Carrier.Spin.Run (Identifies)
open Chain.Scale.Report.Gain.Carrier.Spin.Signal (stationaryKernel)
open Chain.Scale.Report.Gain.Carrier.Spin.Drive (Spans)

universe u

variable {A I : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    [Fintype I] {m N L : ℕ} {ν : ProbabilityMeasure Ω} {Q : FieldLaw 2} {Δ : ℝ}
    {v : Model Q Δ m A} {q : ℕ → Letters A} {Y : Measurement I ν v.K v.U.letter q}
    {ι : Type} {l : Filter ℕ} {G : Filter ι} {a K S : ι → ℕ} {B ε η γ κ : ℝ}
    {M₀ : ℕ → (I → ℝ) →L[ℝ] I → ℝ} {U₀ : (I → ℝ) →ₗ[ℝ] Hilbert v.q}
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {hc : Meet.Mixing.Interior v.K} {hκ : 0 < κ} {hq : ∀ s j, Lower (chain q (a s) j) κ}
    {E : Detector A X} {hN : E.sites ⊆ box N} {hs : ∀ s, N ≤ S s}

structure Seed (Y : Measurement I ν v.K v.U.letter q) (B : ℝ) (G : Filter ι)
    (K : ι → ℕ) (M₀ : ℕ → (I → ℝ) →L[ℝ] I → ℝ) (U₀ : (I → ℝ) →ₗ[ℝ] Hilbert v.q)
    (hc : Meet.Mixing.Interior v.K) (hκ : 0 < κ) (hq : ∀ s j, Lower (chain q (a s) j) κ)
    (E : Detector A X) (hN : E.sites ⊆ box N) (hs : ∀ s, N ≤ S s) where
  record : ∀ s, Record I q (a s)
  genuine : ∀ᶠ s in G, Genuine Y (3*K s+1) (record s)
  charged : ∀ᶠ s in G, Charged Y (a s) (3*K s+1) B
  uniform : Uniform Y B
  trends : Trends G K (fun s => (record s).data.history) M₀
    (stationaryKernel (advance v.homogeneous (model_positive v) v.fixed) U₀ M₀)
  inverse : Pin.Window G K (fun s => padded (K s) (record s).data.history.M M₀) X
  fixed : ∀ x, inverse.pin x = ∑' j, M₀ j (inverse.pin x)
  measured : ∀ x, Sensor.law (Sensor.panel v.fixed v.homogeneous E hN
    (stationaryKernel (advance v.homogeneous (model_positive v) v.fixed) U₀ M₀)) (inverse.pin x) = x
  calibrated : ∀ᶠ s in G, Forward.Calibrated (K s) (K s)
    (Forward.detector hc hκ (hq s) (hs s) E hN (K s)) (record s).data.history.L (inverse.solve s)

def Sensing (ν : ProbabilityMeasure Ω) (η : ℝ) (L : ℕ) : Prop :=
  ∃ ω > (0:ℝ), ∀ m : ℕ, ∀ d > (0:ℝ), ∃ C > (0:ℝ), Sensor.Bounds ν η L 2 m ω d C

theorem sensing (hν : IsFreeBoundaryState betaChi ν) :
    ∃ η > (0:ℝ), ∃ L : ℕ, Sensing ν η L := by
  obtain ⟨η,hη,L,h⟩ := Sensor.bounds hν
  exact ⟨η,hη,L,h 2 le_rfl⟩

theorem seed [G.NeBot] [CompleteSpace X] [FiniteDimensional ℝ X]
    (hν : IsFreeBoundaryState betaChi ν) (hY : Prepared Y l B) (hw : Matched Y l v.q M₀ U₀)
    (hpin : Pinnable X M₀) (hid : Identifies v hN M₀ U₀ γ) (hγ : 0 < γ)
    (hB : Sensing ν η L) (hε : ε ≤ η)
    (ho : (0:Site) ∉ v.K.cell) (hm : 0 < m) (hp : Lower v.q κ)
    (hh : ∀ s j, Homogeneous (chain q (a s) j))
    (hK : Tendsto K G atTop) (ha : Spans l G a K)
    (hn : ∀ᶠ s in G, K s+2*N+4 ≤ S s)
    (hwin : Interior.Windows G ν hc (fun s => chain q (a s)) κ ε L K) :
    Nonempty (Seed Y B G K M₀ U₀ hc hκ hq E hN hs) := by
  obtain ⟨hu,d,hd,D,hD,r,hr,h⟩ := hY
  obtain ⟨e,g⟩ := h hK ha
  obtain ⟨ω,hω,h⟩ := hB
  obtain ⟨C,hC,hb⟩ := h m d hd
  let hp' := fun s j => positive (hq s j) hκ
  have ht := g.sequence.trends hw hp' hh v.fixed v.homogeneous (model_positive v)
  have hz := hid (g.sequence.symmetric v hw hν hp')
    (g.sequence.stationary ht hp' (model_positive v)) γ hγ le_rfl
  obtain ⟨w,hf,hm,hcal⟩ := g.measure ht (hκ := hκ) (hq := hq) (hs := hs) hpin hb hC hω
    hD hr hd ho hm hε hp hh hn hwin hz.separates
  exact ⟨e,g.genuine,g.charged,hu,ht,w,hf,hm,hcal⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Physical
end
