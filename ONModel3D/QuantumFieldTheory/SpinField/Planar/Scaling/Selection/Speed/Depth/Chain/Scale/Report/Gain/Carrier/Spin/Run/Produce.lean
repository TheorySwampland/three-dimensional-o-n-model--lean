module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Run.Trend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Run.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Run.Generate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive.Build

/-! Choose the histories on the controlled samples, identify both
stationary kernels and retain their normalized detector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Run

open Filter Finset MeasureTheory Reference
open Selection.Meet.Reading (Hilbert)
open Recovery.Layer.Band (Tree.Visits)
open Recovery.Layer.Band.Tree (power)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Report (Law)
open Sweep (History positions position_fst position_bound positions_neBot)
open Contact (Words Follows)
open Critical
open Selection.Letter.Packet.Field (Model)
open scoped Topology
open NonGaussian (betaChi)
open Thermal.Exclusion.Wall.Prediction (Pin)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {A I : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    [Fintype I] {m : ℕ} {ν : ProbabilityMeasure Ω} {U : Channel (width m) A}
    {β : Group3 →* Equiv.Perm A} {q : ℕ → Letters A}

open Signal (stationaryKernel ColumnBounds symmetricSubspace)
open Contact (model_positive)
open Sweep (Resolved)
open Drive (Produces Spans Builds)

variable {Q : FieldLaw 2} {Δ : ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E : Detector A X} {N : ℕ}
    {v : Model Q Δ m A} {M₀ : ℕ → (I → ℝ) →L[ℝ] I → ℝ} {U₀ : (I → ℝ) →ₗ[ℝ] Hilbert v.q}

def Identifies (v : Model Q Δ m A) (hN : E.sites ⊆ box N)
    (M₀ : ℕ → (I → ℝ) →L[ℝ] I → ℝ) (U₀ : (I → ℝ) →ₗ[ℝ] Hilbert v.q) (γ₀ : ℝ) : Prop :=
  let L₀ := stationaryKernel (Carrier.advance v.homogeneous (model_positive v) v.fixed) U₀ M₀
  (∀ x : I, U₀ (Pi.single x 1) ∈ symmetricSubspace v) →
  ColumnBounds (model_positive v) L₀ →
  ∀ γ, 0 < γ → γ ≤ γ₀ → Resolved v.fixed v.homogeneous (model_positive v) hN M₀ L₀ γ

variable {Y : Measurement I ν v.K v.U.letter q} {l : Filter ℕ}
    {hN : E.sites ⊆ box N} {γ₀ : ℝ}

theorem produces (hν : IsFreeBoundaryState betaChi ν)
    (hY : Available Y l) (hw : Matched Y l v.q M₀ U₀) (hu : Moments Y)
    (hid : Identifies v hN M₀ U₀ γ₀) {k N₀ : ℕ} {ρ ρ₀ d D d' b S C : ℝ}
    (hg : Generates Y k N₀ ρ ρ₀ d D d' b S C) :
    Produces I v.U.letter l q v.fixed v.homogeneous (model_positive v) hN k N₀ ρ ρ₀ d D d' b S C γ₀ := by
  intro ι F _ a K p hp hh V y B P D₀ T γ hγ hγ' hK ha heq hz hV hpay
  have heq' : p = fun s => chain q (a s) := funext heq
  subst p
  let good (s : ι) (W : Entry I q (a s)) :=
    Recorded Y (3*K s+1) W ∧ W.history.Estimates (hp s) k (3*K s+1) d D ρ (y s) ∧
      W.history.Related (hh s) (V s) k (3*K s+1) d T (P s)
  have hactive := hY ha
  have hex : ∀ᶠ s in F, ∃ W, good s W := by
    filter_upwards [hactive,hz,hV,hpay] with s hs hz hV hpay
    exact hg (hp s) (hh s) hs hz hV hpay.1 hpay.2.1 hpay.2.2.1 hpay.2.2.2
  choose! W hW using fun s (h : ∃ W, good s W) => h
  have hs := hex.mono fun s h => hW s h
  have r : Sequence Y l F a K W := ⟨hK,ha,hu,hactive,hs.mono fun _ h => h.1⟩
  have ht := r.trends hw hp hh v.fixed v.homogeneous (model_positive v)
  exact ⟨fun s => (W s).history,M₀,_,hs.mono fun _ h => h.2.1,hs.mono fun _ h => h.2.2,ht,
    hid (r.symmetric v hw hν hp) (r.stationary ht hp (model_positive v)) γ hγ hγ'⟩

universe u

theorem builds (I : Type) [Fintype I] (hν : IsFreeBoundaryState betaChi ν)
    {H : ℝ} (hH : 0 < H) (hp : Pin H) :
    ∃ δ₀ > (0:ℝ), ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
      [Nonempty A] {m : ℕ} {Q : FieldLaw 2} {Δ : ℝ} {v : Model Q Δ m A}
      {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
      {E : Detector A X} {N : ℕ} {hN : E.sites ⊆ box N}
      {q : ℕ → Letters A} {l : Filter ℕ} {Y : Measurement I ν v.K v.U.letter q}
      {M₀ : ℕ → (I → ℝ) →L[ℝ] I → ℝ} {U₀ : (I → ℝ) →ₗ[ℝ] Hilbert v.q} {γ₀ : ℝ},
      1 ≤ m → Y.δ ≤ δ₀ → 2*((width m:ℝ)^3*H*Y.η) ≤ 1 →
      Available Y l → Matched Y l v.q M₀ U₀ → Identifies v hN M₀ U₀ γ₀ →
      Builds I v.U.letter l q v.fixed v.homogeneous (model_positive v) hN γ₀ := by
  obtain ⟨δ₁,hδ₁,hgen⟩ := generate I hν hH hp
  obtain ⟨δ₂,hδ₂,hmo⟩ := moments I hν hH hp
  refine ⟨min δ₁ δ₂,lt_min hδ₁ hδ₂,?_⟩
  intro A _ _ _ _ m Q Δ v X _ _ E N hN q l Y M₀ U₀ γ₀ hm hδ hη ha hw hid k hk
  have hu := hmo Y (hδ.trans (min_le_right _ _)) hη
  obtain ⟨ρ,hρ,ρ₀,hρ₀,hg⟩ := hgen Y hm (hδ.trans (min_le_left _ _)) hη k hk
  refine ⟨ρ,hρ,ρ₀,hρ₀,?_⟩
  intro N₀ d' hd' b hb d₀ hd₀
  obtain ⟨d,hd,hdd,D,hD,S,hS,C,hC,hg⟩ := hg N₀ d' hd' b hb d₀ hd₀
  exact ⟨d,hd,hdd,D,hD,S,hS,C,hC,produces hν ha hw hu hid hg⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Run
