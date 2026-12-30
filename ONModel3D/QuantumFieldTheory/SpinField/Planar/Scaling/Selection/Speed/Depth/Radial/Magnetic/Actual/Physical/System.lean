module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Physical.Stable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Interior.Result

/-! Common prerequisites for constructing all jets and estimating
the difference between those jets and any other actual solution. -/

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
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {hc : Meet.Mixing.Interior v.K} {hκ : 0 < κ}
    {E : Detector A X} {hN : E.sites ⊆ box N} {hs : ∀ s, N ≤ S s}

structure System (ν : ProbabilityMeasure Ω) (v : Model Q Δ m A) (l : Filter ℕ)
    (q : ℕ → Letters A) (E : Detector A X) (ε : ℝ) (L : ℕ) where
  I : Type
  finite : Fintype I
  N : ℕ
  sites : E.sites ⊆ box N
  Y : Measurement I ν v.K v.U.letter q
  B : ℝ
  M₀ : ℕ → (I → ℝ) →L[ℝ] I → ℝ
  U₀ : (I → ℝ) →ₗ[ℝ] Hilbert v.q
  matching : Matched Y l v.q M₀ U₀
  γ₀ : ℝ
  positive : 0 < γ₀
  builds : Spin.Drive.Builds I v.U.letter l q v.fixed v.homogeneous (model_positive v) sites γ₀
  start : ∀ {ι : Type} {G : Filter ι} [G.NeBot] {a K S : ι → ℕ} {κ : ℝ}
    (hc : Meet.Mixing.Interior v.K) (hκ : 0 < κ) (hq : ∀ s j, Lower (chain q (a s) j) κ)
    (hs : ∀ s, N ≤ S s) (hh : ∀ s j, Homogeneous (chain q (a s) j)),
    (0:Site) ∉ v.K.cell → 0 < m → Lower v.q κ → Tendsto K G atTop → Spans l G a K →
    (∀ᶠ s in G, K s+2*N+4 ≤ S s ∧ 2*K s ≤ S s ∧ exp (2*K s) ≤ 1+(S s:ℝ)) →
    Interior.Windows G ν hc (fun s => chain q (a s)) κ ε L K →
    ∃ w : Seed Y B G K M₀ U₀ hc hκ hq E sites hs, w.Stable hh
  interior : ∃ η ≥ ε, ∃ J ≤ L, Interior.Improves.{0} ν η J

def Applies (I : Type) [Fintype I] (ν : ProbabilityMeasure Ω) (H δ : ℝ) (L : ℕ) : Prop :=
  ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {m N : ℕ} {Q : FieldLaw 2} {Δ : ℝ}
    {v : Model Q Δ m A} {q : ℕ → Letters A} {Y : Measurement I ν v.K v.U.letter q}
    {l : Filter ℕ} {B γ : ℝ} {M₀ : ℕ → (I → ℝ) →L[ℝ] I → ℝ}
    {U₀ : (I → ℝ) →ₗ[ℝ] Hilbert v.q}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [FiniteDimensional ℝ X]
    {E : Detector A X} {hN : E.sites ⊆ box N},
    1 ≤ m → Y.δ ≤ δ → 2*((width m:ℝ)^3*H*Y.η) ≤ 1 →
    Available Y l → Matched Y l v.q M₀ U₀ → Pinnable X M₀ → 0 < B → Bounded Y l B →
    Identifies v hN M₀ U₀ γ → 0 < γ → Nonempty (System ν v l q E Y.δ L)

theorem applies (I : Type) [Fintype I] (hν : IsFreeBoundaryState betaChi ν)
    {H : ℝ} (hH : 0 < H) (hp : Thermal.Exclusion.Wall.Prediction.Pin H) :
    ∃ δ > (0:ℝ), ∃ L : ℕ, Applies I ν H δ L := by
  obtain ⟨δ₁,hδ₁,h₁⟩ := prepare I hν hH hp
  obtain ⟨δ₂,hδ₂,h₂⟩ := Spin.Run.builds.{0} I hν hH hp
  obtain ⟨δ₃,hδ₃,L₃,h₃⟩ := sensing hν
  obtain ⟨δ₄,hδ₄,L₄,h₄⟩ := pricing.{0} hν
  obtain ⟨δ₅,hδ₅,L₅,h₅⟩ := Interior.result.{0} hν
  refine ⟨min (min δ₁ δ₂) (min (min δ₃ δ₄) δ₅),
    lt_min (lt_min hδ₁ hδ₂) (lt_min (lt_min hδ₃ hδ₄) hδ₅),max (max L₃ L₄) L₅,?_⟩
  intro A _ _ _ _ m N Q Δ v q Y l B γ M₀ U₀ X _ _ _ _ E hN hm hδ hη ha hw hpin hB hb hid hg
  obtain ⟨⟨e₁,e₂⟩,⟨e₃,e₄⟩,e₅⟩ := (show (Y.δ ≤ δ₁ ∧ Y.δ ≤ δ₂) ∧
    (Y.δ ≤ δ₃ ∧ Y.δ ≤ δ₄) ∧ Y.δ ≤ δ₅ by simpa only [le_min_iff] using hδ)
  have hY := h₁ Y hm hB e₁ hη ha hb
  refine ⟨I,‹Fintype I›,N,hN,Y,B,M₀,U₀,hw,γ,hg,h₂ hm e₂ hη ha hw hid,?_,
    δ₅,e₅,L₅,le_max_right _ _,h₅⟩
  intro ι G _ a K S κ hc hκ hq hs hh ho hm hv hK hspan hsize hwin
  have hw' := hwin.lower (le_max_left _ _)
  obtain ⟨w⟩ := seed (hκ := hκ) (hq := hq) (hs := hs) hν hY hw hpin hid hg h₃ e₃ ho hm hv
    hh hK hspan (hsize.mono fun _ h => h.1) (hw'.lower (le_max_left _ _))
  exact ⟨w,h₄ w hh ho hm e₄ hsize (hw'.lower (le_max_right _ _))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Physical
