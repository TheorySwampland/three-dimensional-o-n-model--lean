module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response.Sample

/-! Restore constants, signs and the exact finite sets of physical labels in the stationary sampler. -/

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

include hn hγ h₀ hφ

theorem constant (c : ℝ) : Matches (fun _ => c) (algebraMap ℝ (Jet ℂ n) c) := by
  have hc := measured hn hγ h₀ hφ
    (show AnalyticAt ℝ (fun _ : Fin d → ℝ => c) 0 from analyticAt_const)
  rw [Letter.Period.Magnetic.Germ.sample_const,map_smul,map_one] at hc
  exact hc.congr .rfl ((Algebra.smul_def c (1:Jet ℂ n)).trans (mul_one _))

theorem scale (c : ℝ) (hf : Matches f a) : Matches (fun τ => c * f τ) (c • a) := by
  exact ((constant hn hγ h₀ hφ c).mul hf).congr .rfl (Algebra.smul_def c a).symm

theorem negative (hf : Matches f a) : Matches (fun τ => -f τ) (-a) := by
  simpa only [neg_mul,one_mul,neg_smul,one_smul] using scale hn hγ h₀ hφ (-1) hf

omit hn hγ h₀ hφ in
theorem single_sum {ι : Type} (T : Finset ι) {h : ι → ℝ → ℝ} {u : ι → Jet ℂ n}
    (hh : ∀ i ∈ T, Matches (h i) (u i)) :
    Matches (fun τ => ∑ i ∈ T, h i τ) (∑ i ∈ T, u i) := by
  have ht := Matches.sum (fun i : ↥T => hh i.val i.property)
  exact ht.congr (.of_forall fun τ => sum_attach T (fun i => h i τ)) (sum_attach T u)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response
end
