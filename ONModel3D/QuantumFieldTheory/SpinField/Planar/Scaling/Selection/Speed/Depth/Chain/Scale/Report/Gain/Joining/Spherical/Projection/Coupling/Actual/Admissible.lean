module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Extension.Registered
import Mathlib.Tactic.Linarith

/-! Include the entire real chart and its analytic extension at the same marked price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual

open Network Network.Flow
open Network.Eliminate (low Label)
open Calibration.High (Supply)
open Calibration.High.Reprice (Transport)
open Calibration.Parent.Seed
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open Critical
open Critical.Interaction (UnitTwoPoint Kernel)
open Filter
open scoped Classical Topology Ring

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
    {η μ : Wide} {X : Supply κ Q Δ p d u η}
    (J : Transport t.result.valid t.result.bound t.gain X)

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open Registration
open Pressure.Convolution.Raw (Priced)
open Footprint (SeedPair)
open Mixed.Magnetic (mark width)

variable {U K ε C : ℝ}
    {kit : Atlas.Column.Kit X.F u Δ η} (c : Atlas.Column.Selected X kit)

open Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension (itemBudget Admissible)
open Equator.Rigid (normalizedKernel)

local notation "D₀" =>
  (LinearMap.toContinuousLinearMap (Mark.gram t.frame (Grade.law (normalizedKernel Q) Δ)))⁻¹ʳ

def Priceable (μ : Wide) (M : Model t.frame) :=
  Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension.Admissible t.gain t.book μ (t.frame.slice t.gain.sheet μ.width)
    (LinearMap.toContinuousLinearMap (Mark.gram t.frame (Grade.law (normalizedKernel Q) Δ)))⁻¹ʳ Δ M

include J in
theorem admissible (hu : t.frame.protect ≤ U) (hF : Fit {t.frame with protect := U})
    (hU : 2*(16*(t.frame.protect*t.frame.period)) ≤ U)
    (hl : 12 ≤ l) (hK : 24 ≤ K) (hm : Margin t.frame X.F K kit.σ ε)
    {ζ w : ℝ} (hζ : 0 < ζ) (hζ' : ζ ≤ ε) (hw : 0 < w) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), ∃ μ : Wide, μ.val = x/2 ∧ 0 < μ.val ∧ μ.val < w ∧
      ∀ C : ℝ, ∃ B ≥ (1:ℝ), ∃ B' ≥ (1:ℝ), ∀ C₀ : ℝ,
        ∃ (M : Model t.frame) (s : Spacing),
          C₀ ≤ M.cost ∧ Registered t c μ C U K ε M s ∧ Priceable t μ M ∧
          Covered t (X := X) μ C U B ζ hζ M ∧ Jointly t (X := X) μ C U B' ζ hζ M := by

  have ht : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hp := (ht.div_const 2).mul_const (Mixed.Pocket.surface (width t.frame t.book))
  rw [zero_div,zero_mul] at hp
  filter_upwards [fixed t J c hu hF hU hl hK hm hζ hζ' hw,
    hp.eventually_le_const hm.positive] with x hx hε
  obtain ⟨μ,hx',hp,hsmall,h⟩ := hx
  refine ⟨μ,hx',hp,hsmall,fun C => ?_⟩
  obtain ⟨B,hB,B',hB',h⟩ := h C
  let E := itemBudget t.gain t.book μ (t.frame.slice t.gain.sheet μ.width) D₀ Δ ε (K/4)
  refine ⟨B,hB,B',hB',fun C₀ => ?_⟩
  obtain ⟨M,s,hc,hR,hp',hj⟩ := h (max C₀ E)
  refine ⟨M,s,(le_max_left ..).trans hc,hR,⟨?_,hR.marked.ge,?_⟩,hp',hj⟩
  · have hr : M.radius = K/4 := by linarith only [hR.configured.size]
    rw [hR.loss,hr]
    exact (le_max_right ..).trans hc
  rw [hx',hR.loss]
  exact hε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual
end
