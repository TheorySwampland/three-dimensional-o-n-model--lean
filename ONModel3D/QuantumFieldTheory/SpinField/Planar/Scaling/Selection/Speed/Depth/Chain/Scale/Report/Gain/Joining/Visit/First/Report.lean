module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.First.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Bound.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Symmetry.Kernel

/-! Each stationary point has the finite reports of the projected cylinder on the attracting branch. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Survey

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Short (units locations)
open Letter.Stationary (Generates)
open UniqueCFT.Rigidity.Arc (complexSeries)
open Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical (Data Heights KernelBound)
open MvPowerSeries Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Letter.Packet.Field.Model Q Δ m A}
    {s : Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {α : ℝ} {u : Short.Free.Fields a α}
    {κ : Type} [Fintype κ] {F : Frame κ} {o : F.Tables} {η : Wide}
    (y : Survey u o η)
    {σ : Type} [Fintype σ] {g : σ → (Fin r → ℝ) → ℝ}
    {I : Type*} {l : Filter I} {z : I → (Fin r → ℝ)} {P : I → FieldLaw 2}

open Speed.Depth.Chain.Scale.Report.Gain.Joining
open Spherical.Pressure (Calibrated)
open Spherical.Moment (generate)
open Equator.Rigid (normalizedLaw)
open Planar.Recovery.Letter.Restart.Symmetry (Group3)
open Letter.Packet.Field.Symmetry (Covariant)
open Slot (Mass)

variable {κ₁ Θ : Type} [Fintype Θ] {F₀ : Frame κ₁} {o₁ : F₀.Tables}
    {b δ q : ℝ} {ρ : Group3 →* Equiv.Perm A} {G : Initial.Layout F₀ b q}
    {T : Reader A} {B : Network.Table.Map F₀.Tone → A → Mass F₀ b}
    {S : Letter.Period.Magnetic.Report.Step F₀ b Δ δ m A Θ} {Y : ℝ → A → Mass F₀ b}
    {p : Seminorm ℝ (SpinTest 2)} {C : ℝ}
    {x : (Fin r → ℝ) → Network.Table.Map F₀.Tone}

local notation "P₀" => Initial.Orbit.project (F := F₀) (u := b) ρ
local notation "filt" => 𝓝[Set.ofPred (fun z : Fin r → ℝ => (fun i => g i z) = 0)] 0

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

theorem finite_reports (hi : Letter.Stationary.Generates (fun i => complexSeries (Fin r) (a.drift i)) g)
    (hg : ∀ i, AnalyticAt ℝ (g i) 0) (hd : Initial.Admissible F η (Δ+δ))
    (hr : Meet.Restart.Regular T) (hc : Covariant ρ T)
    (hδ : Slot.Gauge o₁ S.η Δ) (hb : S.op.base = F₀.slice o₁ S.η.width)
    (hY : AnalyticAt ℝ Y Δ) (hσ : 0 < δ) (hΔ : 0 < Δ)
    (hs : Δ + 4*δ < 3/2) (hl : Placement.loss F₀ S.η.val ≤ δ)
    (hV : ∀ d, |d-Δ| ≤ δ → Initial.Moving.Certified G S.η d (Y d) T)
    (ha : Calibration.Stationary.Attracts S P₀ (Initial.Orbit.project ρ (Y Δ)) B)
    (hp : 0 < b) (hx : Tendsto x (𝓝 0) (𝓝 S.op.base))
    (hv : ∀ᶠ z in filt, Recovery.Full.Step.Advances S v.K ρ hp o₁ (x z))
    (ho : ∀ᶠ z in filt, Precision.Probe.Ordinary S.η (F₀.put o₁ S.η.width (x z))
      (y.kernel z) (y.exponent z) ∧ Slot.dimension o₁ S.η (x z) = y.exponent z)
    (hk : ∀ᶠ z in filt, Critical.Interaction.Conformal (y.kernel z) (y.exponent z))
    (ht : ∀ᶠ z in filt, Calibrated (normalizedLaw Q) p C (generate (y.kernel z))) :
    ∀ᶠ z in filt, Letter.Stationary.FiniteAt v.K T (generate (y.kernel z))
      (Cylinder.cylinder S.protect hp S.region.small S.η o₁ (x z) (B (x z))) := by
  have hh := Recovery.Full.Step.calibrated (Q := normalizedLaw Q) (p := p) (C := C)
    hr hc hδ hb hY hσ hΔ hs hl hV ha hp v.K
  filter_upwards [ht,hk,ho,hv,(hx.mono_left nhdsWithin_le_nhds).eventually hh,
    (y.priced_at hi hg hΔ (lt_add_of_pos_right Δ hσ)).filter_mono nhdsWithin_le_nhds,
    (y.signed_law hi hg).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
    with z h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  exact h₅ _ _ _ h₃.2 h₄ h₃.1 (fun n c x _ π => y.exchangeable z n π c x) h₂
    (fun μ hμ => ⟨y.compact_moments hd (h₆ h₈) hμ,h₇ h₈ μ hμ⟩) h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Survey
end
