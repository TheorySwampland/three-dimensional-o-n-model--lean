module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Trial.Values

/-! A single interval of the analytic input works at every depth,
including the full Taylor sum and absolute convergence at the real point. -/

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


open Calibration.Parent.Seed
open Shield.Frontier.Letter.Activation.Record.Arc
open Atlas (Cell)
open Acceleration.Start
variable {t J c f L₀ δ₀} (a : Window t J c f L₀ δ₀)

variable [NormedAddCommGroup I] [NormedSpace ℝ I] {a}
    (b : Center a) {R : ℝ} {γ : ℝ → I}
    (E₁ : Surface.Extension.Input t.gain a.μ (a.x ∘ γ) (a.dual ∘ γ) (δ₀ ∘ γ) Δ R)
    {M : Model t.frame} {n : ℕ}

include b in
theorem Center.values (h₀ : γ 0 = 0) (ht : Tendsto γ (𝓝[≠] 0) f)
    (hc : Priceable t a.μ M) (hn : 0 < n) (hm : M.radius * (1/(n:ℝ)) ≤ 1) :
    Nonempty (Values a γ E₁ M n) := by
  have hC : Surface.Extension.Admissible t.gain t.book a.μ
      ((a.x ∘ γ) 0) ((a.dual ∘ γ) 0) Δ M := by
    rw [Function.comp_apply,Function.comp_apply,h₀,b.base,b.dual]
    exact hc
  have hh : Tendsto id (𝓝[≠] (0:ℝ)) (𝓝[≠] 0) := tendsto_id
  have hp : ∀ᶠ y : ℝ in 𝓝[≠] 0, ∃ v : Grade.Raw t.gain t.book a.μ a.C (bound X) Δ,
      Surface.Extension.Fits (a.x ∘ γ) (a.dual ∘ γ) (δ₀ ∘ γ) (id y) v := by
    filter_upwards [ht.eventually a.observed] with y hy
    obtain ⟨_,_,v,hv⟩ := hy
    exact ⟨v,hv.exponent,hv.sheet,hv.dual⟩
  obtain ⟨T,hT,hR,hv⟩ := E₁.raw_family t.result.valid.fit t.book_ends hh hp hC hn hm (Cell n) Unit
  exact ⟨⟨T,hT,hR,hv,fun u hu x hx =>
    Global.registered_series E₁ t.result.valid.fit t.book_ends hh hp hC hu hn hm (hT u)
      (fun y hy => hv y hy u hu) hx⟩⟩

end Coupling.Actual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
