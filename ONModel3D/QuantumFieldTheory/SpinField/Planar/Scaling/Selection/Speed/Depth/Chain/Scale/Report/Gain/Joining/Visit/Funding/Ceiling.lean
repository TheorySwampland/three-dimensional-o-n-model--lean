module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Funding.Observed
import Mathlib.Tactic.Linarith

/-! The central template bounds all stationary samples at a chosen width independently of the final trajectory. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit

universe uΞ

open Filter Network Network.Flow Acceleration
open Network.Eliminate (low Label)
open High (Supply)
open High.Reprice (Transport)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open Critical
open scoped Classical Topology

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {Q : FieldLaw 2} {Δ p P d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    [FiniteDimensional ℝ (low Q Δ P)] {sp : Flow.Spectrum Q Δ} {r : ℕ}
    {e : OrthonormalBasis κ ℝ (low Q Δ P)}
    {q : OrthonormalBasis ι ℝ (sector sp.system sp.orthogonal P)}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen sp.system sp.orthogonal 3)}
    {r₀ r₁ L price : ℝ} {β l : ℕ} {c₀ : κ → Label r₀ r₁ →₀ ℝ}
    {d₀ : κ → Mobius.Table.Outside →₀ ℝ}
    (t : Grade.Template sp e q y r₀ r₁ L β l c₀ d₀ price)
    {η μ θ : Wide} {X : Supply κ Q Δ p d u η}
    (J : Transport t.result.valid t.result.bound t.gain X)

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

open Critical.Interaction (OrthogonalLaw Kernel)
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Period.Magnetic.Short.Free (Fields)
open Letter.Period.Magnetic.Print (scaled)
open Letter.Packet.Field.Annulus.Symmetry.Physical (Sample)
open Equator.Rigid (normalizedLaw normalizedKernel)
open UniqueCFT.Rigidity.Arc (complexSeries)
open Precision.Seed.Bare.Rooted (ChartPrint FieldChart FieldPrint)
open QFTInfra.Foundation Stress

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {m : ℕ} {v₀ : Letter.Packet.Field.Model Q Δ m A}
    {s : Setup v₀ r}
    {a : StationaryCoordinates v₀.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v₀.estimates s.dynamics.Q) v₀.q s.dynamics.F}
    {α : ℝ} {W : Fields a α} {σ : ℝ} {k : ℕ}
    {κ₀ : Type} [Fintype κ₀] {F₀ : Frame κ₀} {o₀ : F₀.Tables} {η₀ : Wide}
    (V : Grade.Survey W o₀ η₀)
    {τ : Type} {g : τ → (Fin r → ℝ) → ℝ}

variable {t J V}
    {x : (Fin r → ℝ) → Table.Map t.frame.Tone} {γ : ℝ → Fin r → ℝ}
    {hμ : μ.val ≤ 1/10} {I : Type uΞ} {l₀ : Filter I} {z : I → ℝ}
    {L' p' d' u' : ℝ} {η' : Wide}
    [FiniteDimensional ℝ (low Q Δ p')]
    {t' : Grade.Template sp e q y r₀ r₁ L' β l c₀ d₀ price}
    {X' : Supply κ Q Δ p' d' u' η'}

open Shield.Frontier.Letter.Activation
open Shield.Frontier.Letter.Activation.Record
open Shield.Frontier.Letter.Activation.Record.Arc
open Spherical.Projection.Registration (Model)
open scoped Ring

local notation "S₀" => X.atWidth μ hμ
local notation "f₀" => x ∘ γ
local notation "y₀" => J.move ∘ (x ∘ γ)
local notation "D₁" => inverse (S₀) ∘ (y₀)
local notation "d₁" => V.exponent ∘ γ

variable {hg : Supply.Gap σ Q Δ d'} {k' : ℕ}
    {v' : I → Table.Map X'.F.Tone} {f' : I → Table.Map t'.frame.Tone}
    {P₀ : I → FieldLaw 2}


local notation "C₁" => (2 + max 1 ‖t.gain.sheet‖)
local notation "A₁" => (1 + ‖(LinearMap.toContinuousLinearMap
  (Mark.gram t.frame (Grade.law (normalizedKernel Q) Δ)))⁻¹ʳ‖)

theorem OnArc.ceiling
    (h : OnArc.{uΞ} t J V g μ hμ x γ) (hz : Tendsto z l₀ (𝓝[≠] 0)) :
    ∀ᶠ i in l₀, max 1 ‖t.frame.put t.gain.sheet μ.width ((f₀) (z i))‖ ≤ C₁ ∧
      ∀ j k, |Mark.Book.entry ((D₁) (z i)).toLinearMap j k| ≤ A₁ := by
  have hw := hz.mono_right nhdsWithin_le_nhds
  have hf := h.2.1.continuousAt.tendsto.comp hw
  have hd := h.2.2.2.1.continuousAt.tendsto.comp hw
  rw [h.1] at hf
  rw [h.2.2.1] at hd
  have ht := ((Slot.put_analytic t.gain.sheet μ _).continuousAt.tendsto.comp hf).norm
  rw [t.frame.put_slice] at ht
  filter_upwards [ht.eventually_lt_const (lt_add_one _),hd.eventually (inverse_bound (S₀))]
    with i hi hj
  constructor
  · have h₁ := le_max_left (1:ℝ) ‖t.gain.sheet‖
    have h₂ := le_max_right (1:ℝ) ‖t.gain.sheet‖
    exact max_le (by linarith only [h₁]) (by
      change ‖t.frame.put t.gain.sheet μ.width ((f₀) (z i))‖ < ‖t.gain.sheet‖+1 at hi
      linarith only [hi,h₂])
  intro j k
  have he := hj j k
  rw [zero_inverse t J hμ] at he
  exact he.trans_eq (add_comm _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit
end
