module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual.Ray
import Mathlib.Tactic.Linarith

/-! Every calibrated grid near the same stationary point supports the physical
one-leg trajectory. All rates are chosen before the trial point and depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Coupling.Actual

open Network Network.Flow
open Network.Eliminate (low Label)
open Calibration.High (Supply)
open Calibration.High.Reprice (Transport)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open Critical
open Critical.Interaction (Kernel)
open Equator.Rigid (normalizedKernel)
open Stress.Fusion.Odd (Full)
open Network.Volume (unitVolume)
open Filter
open Registration
open scoped Classical Topology Ring

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {Q : FieldLaw 2} {Δ P d u : ℝ} [FiniteDimensional ℝ (low Q Δ 3)]
    [FiniteDimensional ℝ (low Q Δ P)] {sp : Flow.Spectrum Q Δ} {r : ℕ}
    {e : OrthonormalBasis κ ℝ (low Q Δ P)}
    {q : OrthonormalBasis ι ℝ (sector sp.system sp.orthogonal P)}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen sp.system sp.orthogonal 3)}
    {r₀ r₁ L price : ℝ} {β l : ℕ} {c₀ : κ → Label r₀ r₁ →₀ ℝ}
    {d₀ : κ → Mobius.Table.Outside →₀ ℝ}
    (t : Grade.Template sp e q y r₀ r₁ L β l c₀ d₀ price)
    {η : Wide} {X : Supply κ Q Δ 3 d u η}
    (J : Transport t.result.valid t.result.bound t.gain X)
    {kit : Atlas.Column.Kit X.F u Δ η} (c : Atlas.Column.Selected X kit)
    {I : Type} (f : Filter I) (L₀ : I → Kernel 2) (δ₀ : I → ℝ)

set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 3500000
set_option maxRecDepth 6144

open Chamber (Stride)
open Projection.Tower (Cost)
open Pressure.Grid.Actual (reserve)

variable {t J c f L₀ δ₀} (a : Window t J c f L₀ δ₀)
  {M : Model t.frame} {s : Spacing}
  (h : Registered t c a.μ a.C a.U a.K a.ε M s)

local notation "N" => ((3:ℕ)^(a.w*X.F.long))
local notation "ev" => even t J
local notation "S₀" => Coupling.sectionMap X sp
local notation "H" => Patch.sizeFee t.frame t.book a.μ a.C M
local notation "hp" => (show (0:ℝ) ≤ 3 by norm_num)

open Chamber (Prepared)
open Pressure.Grid.Actual (Config)

include h in
theorem Window.source (P₀ D : ℝ) :
    ∃ D₁ : ℝ, ∃ P₁ > (0:ℝ), ∀ᶠ ξ in 𝓝[>] (0:ℝ), 0 < ξ ∧
    ∀ᶠ m : ℕ in atTop, 4 ≤ ((N^(m+1):ℕ):ℝ)^a.σ ∧
    ∀ {j : Footprint.SeedPair M sp c (128*a.K)⁻¹} {r : Cost (1+Chamber.reserve X sp hp j ev)}
      {k n : ℕ} {p₀ δ B : ℝ}
      {z : Static.Common M (N^(m+1)) k n (reserve M X) D p₀ δ d a.σ B},
      OnGrid t J c h hp j f a.x a.v L₀ δ₀ r kit.σ P₀ ξ m z →
      ∀ e > (0:ℝ), ∀ᶠ i in f, δ₀ i ∈ Set.Ioo (0:ℝ) 1 ∧ 2 ≤ 3-δ₀ i ∧
        ∃ b : Grade.Raw t.gain t.book a.μ a.C (bound X) Δ,
          Observed t X (L₀ i) (δ₀ i) (a.x i) (a.v i) b ∧
          Prepared X sp hp j ev h.configured.geometry h.configured.size s H
            r kit.σ P₀ z.resolution.b m (a.v i) e ∧
          ∃ q : Config X sp M a.K s b (a.v i) m P₀ z.plan, q.Charge D₁ P₁ ξ := by
  obtain ⟨D₁,h₁,P₁,hP,h₀,hξ⟩ := a.signal s M P₀ D
  obtain ⟨V,hV⟩ := a.exterior h
  let Z := Pressure.Hard.Control.motionFee X (Coupling.coefficient X S₀ M a.K H s P₀) D₁
  refine ⟨D₁,P₁,hP,?_⟩
  filter_upwards [hξ] with ξ hξ
  refine ⟨hξ.1,?_⟩
  filter_upwards [a.powers Z] with m hm
  refine ⟨hm.1,?_⟩
  intro j r k n p₀ δ B z hz e he
  filter_upwards [a.observed,hz.localize e he,a.nearby hm.2.1] with i hi hr hn
  obtain ⟨b,hb,hw,w,ha⟩ := hr
  refine ⟨hi.1,hi.2.1,b,hb,hw,w,⟨V,hV b⟩,ha,low_sign t J,h₁,hξ.2,h₀,?_,?_⟩
  · rw [hb.exponent]
    exact ⟨hm.2.1,hi.1.2.le,hm.2.2,hn⟩
  rw [Pressure.Hard.shift,h.loss]
  exact a.integral.le

end Coupling.Actual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
