module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Probe.Vector

/-! Pass the normalized analytic field through each adjacent pair of jets. No convergence of the formal coordinate inverse is assumed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Probe

open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing complexSeries)
open Selection.Valuation (reduction dot_reduction project_reduction)
open Shield.Frontier.Letter.Activation.Record.Arc (coeff expands derivative)
open Residue (Expands coeffApply)
open Filter Finset
open scoped Classical Topology

variable {ι : Type} [Fintype ι] {n : ℕ} {f g : ℝ → ℝ}

open Network.Flow (analytic_apply)
open Network.Flow.Slot.Grid (index_analytic)
open Letter.Period Letter.Period.Magnetic
open Letter.Period.Magnetic.Germ (formal specialize)
open Network.Flow.Joint.Change (array array_read)
open Network.Flow.Grade (Realizes)
open scoped Matrix
variable [DecidableEq ι] {M : ℕ} {Z : ι → MvPowerSeries ι ℝ}
    {B : (ι → ℝ) → (ι → ℝ) →L[ℝ] ι → ℝ}
    {γ : ℝ → ι → ℝ} {ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n}

open Reference.Substitution (mon realizes_mon)

set_option maxHeartbeats 1150000 in
theorem Sampled.coordinate (h : Sampled γ ψ) (i : ι) :
    position ψ i = jet n (fun t => γ t i) := by
  let f : (ι → ℝ) → ℝ := fun z => z i
  have hf : AnalyticAt ℝ f 0 :=
    (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).analyticAt _
  have he : Reference.Substitution.Realizes (MvPowerSeries.X i : MvPowerSeries ι ℝ) f := by
    have hm : mon (Finsupp.single i 1) = f := by
      funext x
      simp [mon,f,Finsupp.single_apply]
    rw [← hm]
    exact realizes_mon _
  have hh := (Germ.realized hf).unique he
  have hX : Realizes Z (MvPowerSeries.X i) f := by
    refine Realizes.make hf ?_
    exact congrArg (Realizes.quotient Z) hh.symm
  change specialize ψ (MvPowerSeries.X i) = jet n (f ∘ γ)
  exact h hX

variable {ρ : QuotientRing ι Z M →ₐ[ℝ] RealJet (n+1)}

theorem Sampled.lower (h : Sampled γ ρ) :
    Sampled γ ((RealJet.project n).comp ρ) := by
  intro p f hf
  exact (congrArg (Jet.project n) (h hf)).trans jet_project

theorem Sampled.vector {I : ι → MvPowerSeries ι ℝ}
    {A : ∀ M, Matrix ι ι (Separated.Quotient Z M)}
    (h : Sampled γ ρ) (hγ : AnalyticAt ℝ γ 0) (h₀ : γ 0 = 0)
    (hB : Driven Z I A B) (hn : n+1 ≤ M) :
    let φ := (RealJet.project n).comp ρ
    (Separated.along ((Nat.le_succ n).trans hn) φ).mapMatrix (A M) *ᵥ
      (fun j => Jet.dot n (specialize ρ (I j))) =
        fun i => jet n (fun t => velocity B γ t i) := by
  intro φ
  refine (hB.dot hn ρ).symm.trans ?_
  funext i
  rw [jet_field hB.analytic hγ h₀,Matrix.mulVec,dotProduct]
  refine sum_congr rfl fun j _ => ?_
  have hp : Sampled γ φ := Sampled.lower h
  rw [h.coordinate,Sampled.entry hp hB.analytic]

theorem Sampled.top_dot (h : Sampled γ ρ)
    {p : MvPowerSeries ι ℝ} {f : (ι → ℝ) → ℝ} (hf : Realizes Z p f) :
    top n (Jet.dot n (specialize ρ p)) = ((n+1:ℕ):ℝ) * coeff 0 (f ∘ γ) (n+1) := by
  rw [h hf,jet,Realization.top_dot,series_at,Complex.ofReal_re]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Probe
end
