module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Analytic.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Analytic.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Analytic.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response.Sample

/-! Match every jet of the stationary chart with the same measured arc. The real monomial channels have the original word as their coefficient table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Estimate

open Finset Filter Network Network.Flow
open Shield.Frontier.Letter.Activation.Record
open Joint.Density (sheet scalar sheet_analytic sheet_base)
open scoped Classical Topology

variable {κ P : Type} [MeasurableSpace P]
    {F G : Frame κ} {o : F.Tables} {d : ℕ}
    (t : Grade.Gain F o) (η : Wide) {x : (Fin d → ℝ) → Table.Map F.Tone}
    (hx : AnalyticAt ℝ x 0) (hb : x 0 = F.slice t.sheet η.width)
    {γ v : ℝ → Fin d → ℝ} (hγ : AnalyticAt ℝ γ 0) (h₀ : γ 0 = 0)
    (hv : AnalyticAt ℝ v 0)
    (hr : G.ratio.val = F.ratio.val) (hc : t.a*F.cost ≤ G.cost)

set_option maxHeartbeats 1500000

local notation "R₀" => Start.Contact.raw F o η ((t.down ∘ x) ∘ γ)

variable {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {T : Tuning κ} {W : Flow.Family → ℝ}
    (hf : Fit F) (S : F.Solvable ι T d o W)

local notation "P₀" => (fun (w : Flow.Family) (q : Flow.Sphere) (i : Fin d) (z : ℝ) =>
  S.density.form (R₀ z) (w,q,i))


open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing realForm)
open Letter.Period
variable {n M : ℕ} {D : Fin d → MvPowerSeries (Fin d) ℝ}
    (hn : n ≤ M) {φ : QuotientRing (Fin d) D M →ₐ[ℝ] RealJet n}
    (hφ : Probe.Sampled γ φ)
    {z : Fin d → Jet ℂ n} (hz : ∀ i, Probe.jet n (fun τ => v τ i) = z i)
local notation "π₀" => AlgHom.comp (Subalgebra.val (realForm n)) (Separated.evaluate hn φ)
local notation "Q₀" => Joint.Density.atPlace η (t.down ∘ x) D M (π₀) z S.density
local notation "X₀" => Joint.Density.word D M (π₀) o η (t.down ∘ x)
local notation "I₀" => place t η (x := x) S γ v

include hγ h₀ hx hφ

include hb hv hz in
theorem place_match (w : Flow.Family) (q : Flow.Sphere) :
    Probe.jet n (I₀ w q) = Q₀ (w,q) := by
  have ha := (t.down.analyticAt _).comp hx
  have hx₀ : (t.down ∘ x) 0 = F.slice o η.width := by
    rw [Function.comp_apply,hb,t.down_slice]
  exact (Response.direction hn hγ h₀ hφ hv hz
    (fun i => Joint.Density.analytic o η ha hx₀ S.density (w,q,i))).jet

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem channels (w : Flow.Family) (u : Jet ℂ n) :
    top n (X₀ w * u) = ∑ j : Fin (n+1), Arc.coeff 0 (fun τ => R₀ τ w) j.val * remainder n j u := by
  have he := Response.word hn hγ h₀ hφ ((t.down.analyticAt _).comp hx) o η w
  rw [← he.jet]
  exact product_top _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Estimate
end
