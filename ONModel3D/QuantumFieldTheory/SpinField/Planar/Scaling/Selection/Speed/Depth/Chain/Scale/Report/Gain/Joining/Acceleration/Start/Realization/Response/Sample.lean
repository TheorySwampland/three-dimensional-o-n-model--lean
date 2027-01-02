module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response.Match
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Act
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Contact.Exterior

/-! Read the stationary sampler on an ordinary word, a quantity, and a direction weighted by the true arc velocity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response

open Letter.Period
open Letter.Period.Magnetic.Germ (sample specialize formal)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing realForm)
open Selection.Valuation (reduction)
open Shield.Frontier.Letter.Activation.Record.Arc (coeff expands)
open Network Network.Flow
open Filter MeasureTheory Finset
open scoped Classical Topology

variable {n : ℕ} {f g : ℝ → ℝ} {a b : Jet ℂ n}

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {κ : Type} {F : Frame κ} {o : F.Tables} {η : Wide}
    {d M : ℕ} {D : Fin d → MvPowerSeries (Fin d) ℝ}
    (hn : n ≤ M) {φ : QuotientRing (Fin d) D M →ₐ[ℝ] RealJet n}
    {γ : ℝ → Fin d → ℝ}
    (hγ : AnalyticAt ℝ γ 0) (h₀ : γ 0 = 0) (hφ : Probe.Sampled γ φ)
    {ξ : (Fin d → ℝ) → Table.Map F.Tone}
    (hx : AnalyticAt ℝ ξ 0) (hb : ξ 0 = F.slice o η.width)
    {v : ℝ → Fin d → ℝ} {z : Fin d → Jet ℂ n}
    (hv : AnalyticAt ℝ v 0) (hz : ∀ i, Probe.jet n (fun τ => v τ i) = z i)
local notation "π₀" => AlgHom.comp (Subalgebra.val (realForm n)) (Separated.evaluate hn φ)
local notation "R₀" => Start.Contact.raw F o η (ξ ∘ γ)
local notation "J₀" => Joint.Density.result D M (π₀) z η ξ
local notation "W₀" => Joint.Density.word D M (π₀) o η ξ

include hγ h₀ hφ

theorem measured {f : (Fin d → ℝ) → ℝ} (hf : AnalyticAt ℝ f 0) :
    Matches (f ∘ γ) ((π₀) (Letter.Period.Magnetic.Germ.sample D M f)) :=
  ⟨hf.comp_of_eq hγ h₀,(hφ (Grade.Realizes.make (p := formal f) hf rfl)).symm⟩

include hx in
theorem word (o : F.Tables) (η : Wide) (w : Flow.Family) :
    Matches (fun τ => Start.Contact.raw F o η (ξ ∘ γ) τ w)
      (Joint.Density.word D M (π₀) o η ξ w) :=
  measured hn hγ h₀ hφ (Mark.datum_analytic o η hx w)

variable {P : Type} [MeasurableSpace P]

include hx hb in
theorem symbol (S : F.Quantity o P) (p : P) :
    Matches (fun τ => S.form (R₀ τ) p) ((π₀) (Joint.Density.read o η ξ D M S p)) :=
  measured hn hγ h₀ hφ (Joint.Density.analytic o η hx hb S p)

include hv hz in
theorem direction {f : Fin d → (Fin d → ℝ) → ℝ}
    (hf : ∀ i, AnalyticAt ℝ (f i) 0) :
    Matches (fun τ => ∑ i, v τ i * f i (γ τ))
      (Joint.Density.row (π₀) z (fun i => Letter.Period.Magnetic.Germ.sample D M (f i))) := by
  have h₁ (i : Fin d) : Matches (fun τ => v τ i) (z i) :=
    ⟨((ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ).analyticAt _).comp hv,hz i⟩
  exact Matches.sum fun i => ((h₁ i).mul (measured hn hγ h₀ hφ (hf i))).congr .rfl (mul_comm ..)

include hx hb hv hz in
theorem result (S : F.Quantity o (P × Fin d)) (p : P) :
    Matches (fun τ => ∑ i, v τ i * S.form (R₀ τ) (p,i)) (J₀ S p) :=
  direction hn hγ h₀ hφ hv hz (fun i => Joint.Density.analytic o η hx hb S (p,i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response
end
