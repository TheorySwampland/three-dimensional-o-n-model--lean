module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Register
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Observe.Account
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Each sufficiently small common width admits one registration model
for local, global and paired exterior readings at any later minimum cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Coupling.Actual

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

open Seed.Cap.Occupied.Observe (Account)
open Seed.Cap.Occupied.Lens (View)
open QFTInfra.Foundation (Point)

def Covered (μ : Wide) (C U B ζ : ℝ) (hζ : 0 < ζ) (M : Model t.frame) : Prop :=
  ∀ (b : Grade.Raw t.gain t.book μ C (bound X) Δ)
    {z : Point 2} {r s : ℝ} (v : View t.frame z r),
      0 < s → Account b v M s U B ζ hζ

include J in
theorem accounts (hu : t.frame.protect ≤ U) (hF : Fit {t.frame with protect := U})
    (hU : 2*(16*(t.frame.protect*t.frame.period)) ≤ U)
    (hl : 12 ≤ l) (hK : 24 ≤ K) (hm : Margin t.frame X.F K kit.σ ε)
    {ζ w : ℝ} (hζ : 0 < ζ) (hζ' : ζ ≤ ε) (hw : 0 < w) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), ∃ μ : Wide, μ.val = x/2 ∧ 0 < μ.val ∧ μ.val < w ∧
      ∀ C : ℝ, ∃ B ≥ (1:ℝ), ∀ C₀ : ℝ, ∃ (M : Model t.frame) (s : Spacing),
        C₀ ≤ M.cost ∧ Registered t c μ C U K ε M s ∧
        Covered t (X := X) μ C U B ζ hζ M := by
  obtain ⟨a,ha,hc⟩ := Seed.Cap.Occupied.Observe.accounts t.gain t.book t.result.valid.fit
    t.book_ends hu hF hU hζ
  have ht : Tendsto (fun x : ℝ => x/2) (𝓝[>] 0) (𝓝[>] 0) := by
    have h₀ : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have h₁ : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
    exact tendsto_nhdsWithin_iff.mpr ⟨by simpa only [zero_div,id_eq] using h₀.div_const 2,
      h₁.mono fun _ hx => half_pos hx⟩
  filter_upwards [ht.eventually (narrow hm t.book (lt_min hw ha))] with x hx
  obtain ⟨μ,hx',hp,hsmall,hprice⟩ := hx
  refine ⟨μ,hx',hp,lt_of_lt_of_le hsmall (min_le_left ..),fun C => ?_⟩
  obtain ⟨E,_,B,hB,h⟩ := hc μ (hsmall.le.trans (min_le_right ..)) C (bound X) Δ
  refine ⟨B,hB,fun C₀ => ?_⟩
  obtain ⟨M,s,hM,hR⟩ := register t J c hu hF hl hK hm hprice C (max E C₀)
  exact ⟨M,s,(le_max_right ..).trans hM,hR,
    h M hR.guard.ge ((le_max_left ..).trans hM) hR.marked.ge (hζ'.trans_eq hR.loss.symm)⟩

end Coupling.Actual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
