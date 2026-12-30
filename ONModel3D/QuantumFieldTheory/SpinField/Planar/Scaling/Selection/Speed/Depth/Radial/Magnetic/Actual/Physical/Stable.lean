module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Physical.Answer
import Mathlib.Tactic.Positivity

/-! Choose the two moment orders independently. The estimate holds
for every smaller time tilt with the same physical solution. -/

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
open Meet.Green (discount discount_pos)
open Reverse (Cost Answer)

variable {A I : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    [Fintype I] {m N L : ℕ} {ν : ProbabilityMeasure Ω} {Q : FieldLaw 2} {Δ : ℝ}
    {v : Model Q Δ m A} {q : ℕ → Letters A} {Y : Measurement I ν v.K v.U.letter q}
    {ι : Type} {l : Filter ℕ} {G : Filter ι} {a K S : ι → ℕ} {B ε η γ κ : ℝ}
    {M₀ : ℕ → (I → ℝ) →L[ℝ] I → ℝ} {U₀ : (I → ℝ) →ₗ[ℝ] Hilbert v.q}
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {hc : Meet.Mixing.Interior v.K} {hκ : 0 < κ} {hq : ∀ s j, Lower (chain q (a s) j) κ}
    {E : Detector A X} {hN : E.sites ⊆ box N} {hs : ∀ s, N ≤ S s}
variable (w : Seed Y B G K M₀ U₀ hc hκ hq E hN hs)

def Seed.Stable (hh : ∀ s j, Homogeneous (chain q (a s) j)) : Prop :=
  ∀ k j : ℕ, 2 ≤ k → 2 ≤ j → ∃ p : ℕ, 1 ≤ p ∧ ∃ d₀ > (0:ℝ), ∃ γ₀ > (0:ℝ),
    ∀ d, 0 < d → d ≤ d₀ → ∀ γ ∈ Set.Ioo (0:ℝ) γ₀, ∀ t : ℕ, 4 ≤ t →
    ∃ A₁ > (0:ℝ), ∃ A₂ ≥ (0:ℝ), ∃ A₃ > (0:ℝ),
      ∀ᶠ s in G, ∃ hstep, w.Solves s (hh s) hstep k j p t d γ A₁ A₂ A₃

def Pricing (ν : ProbabilityMeasure Ω) (η : ℝ) (L : ℕ) : Prop :=
  ∀ {A I : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    [Fintype I] {m N : ℕ} {Q : FieldLaw 2} {Δ : ℝ}
    {v : Model Q Δ m A} {q : ℕ → Letters A} {Y : Measurement I ν v.K v.U.letter q}
    {ι : Type} {G : Filter ι} {a K S : ι → ℕ} {B ε κ : ℝ}
    {M₀ : ℕ → (I → ℝ) →L[ℝ] I → ℝ} {U₀ : (I → ℝ) →ₗ[ℝ] Hilbert v.q}
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {hc : Meet.Mixing.Interior v.K} {hκ : 0 < κ} {hq : ∀ s j, Lower (chain q (a s) j) κ}
    {E : Detector A X} {hN : E.sites ⊆ box N} {hs : ∀ s, N ≤ S s}
    (w : Seed Y B G K M₀ U₀ hc hκ hq E hN hs) (hh : ∀ s j, Homogeneous (chain q (a s) j)),
    (0:Site) ∉ v.K.cell → 0 < m → ε ≤ η →
    (∀ᶠ s in G, K s+2*N+4 ≤ S s ∧ 2*K s ≤ S s ∧ exp (2*K s) ≤ 1+(S s:ℝ)) →
    Interior.Windows G ν hc (fun s => chain q (a s)) κ ε L K → w.Stable hh

theorem pricing (hν : IsFreeBoundaryState betaChi ν) :
    ∃ η > (0:ℝ), ∃ L : ℕ, Pricing.{u} ν η L := by
  obtain ⟨η₁,hη₁,L₁,h₁⟩ := Sensor.estimate hν
  obtain ⟨η₂,hη₂,L₂,h₂⟩ := Reverse.rate hν
  refine ⟨min η₁ η₂,lt_min hη₁ hη₂,max L₁ L₂,?_⟩
  intro A I _ _ _ _ _ m N Q Δ v q Y ι G a K S B ε κ M₀ U₀ X _ _ hc hκ hq E hN hs w hh
    ho hm hε hsize hwin k j hk hj
  obtain ⟨d₀,hd₀,γ₀,hγ₀,p,hp,h⟩ := w.uniform k (by omega)
  obtain ⟨ω,hω,h₁⟩ := h₁ k hk
  obtain ⟨γ₁,hγ₁,h₂⟩ := h₂ j hj
  refine ⟨p,hp,d₀,hd₀,min (min γ₀ γ₁) (min ω w.inverse.ρ),
    lt_min (lt_min hγ₀ hγ₁) (lt_min hω w.inverse.positive),?_⟩
  intro d hd hdd γ hγ t ht
  obtain ⟨⟨hg₀,hg₁⟩,hg₂,hg₃⟩ : (γ < γ₀ ∧ γ < γ₁) ∧ γ < ω ∧ γ < w.inverse.ρ := by
    simpa only [lt_min_iff] using hγ.2
  obtain ⟨ρ,hr,hρ,D,hD,C,hC,hrate⟩ := h d hd hdd γ ⟨hγ.1,hg₀⟩
  obtain ⟨Q₁,hQ,hctrl⟩ := Forward.controls w.inverse (γ := γ) ⟨hγ.1,hg₃⟩
  obtain ⟨R,hR,hdec⟩ := h₁ m (d/2) (half_pos hd)
  obtain ⟨F,hF,P,hP,hrev⟩ := h₂ t ht γ ⟨hγ.1,hg₁⟩ m d hd
  have hM := mul_nonneg (mul_nonneg (mul_nonneg hR.le
    (by positivity : 0 ≤ (1+(N:ℝ))^4)) (Source.factor_pos hd).le) (Sensor.weight_nonneg E hN)
  have hstep : ∀ᶠ s in G, ∀ i < 2*K s,
      v.K.push (chain q (a s) i) = chain q (a s) (i+1) := by
    filter_upwards [hwin] with s h i hi
    exact ((h i 1 hi).step 0 one_pos).2
  refine w.solve hh hk hd hγ.1.le hr hρ hD hC hQ hM hg₂ hF hP hrate hctrl ?_ ?_ hstep
  · filter_upwards [hwin.lower (le_max_left _ _),hsize] with s hw hn
    exact Forward.detector_decay hc hκ (hq s) (hs s) E hN (by omega) hd hdec
      (hw (K s) (K s) (by omega)) ho hm (hε.trans (min_le_left _ _))
      (by have := hn.1; omega) (by have := hn.1; omega) (by have := hn.1; omega) (hh s)
  filter_upwards [hwin.lower (le_max_right _ _),hsize,hstep] with s hw hn hs'
  obtain ⟨hn,hk',he⟩ := hn
  refine hrev hc hκ (hq s) ho hm (hε.trans (min_le_right _ _))
    (fun i hi => (hw i (2*K s-i) (by omega)).initial) hs' (hh s) hk' (by omega) ?_ _
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Physical
