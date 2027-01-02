module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Probe.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Sequence

/-! Choose the same physical arc at every required truncation. Raising the stationary order preserves the entire lower reading. -/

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
open Letter.Period
open Letter.Period.Magnetic.Germ (formal specialize)
open Network.Flow.Joint.Change (array array_read)
open Network.Flow.Grade (Realizes)
open scoped Matrix
variable [DecidableEq ι] {M : ℕ} {Z : ι → MvPowerSeries ι ℝ}
    {B : (ι → ℝ) → (ι → ℝ) →L[ℝ] ι → ℝ}
    {γ : ℝ → ι → ℝ} {ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n}

open Residue.Fixed (chart chart_series chart_zero exists_arc)
open Letter.Stationary (Generates)

variable {τ : Type} [Fintype τ] {g₀ : τ → (ι → ℝ) → ℝ}
    {I₀ : Type*} {l : Filter I₀} [l.NeBot] {u : I₀ → ℝ}
    (hi : Generates (fun i => complexSeries ι (Z i)) g₀)
    (hg : ∀ i, AnalyticAt ℝ (g₀ i) 0) (hZ : ∀ i, MvPowerSeries.constantCoeff (Z i) = 0)
    (hc : AnalyticAt ℝ γ 0) (h₀ : γ 0 = 0)
    (hu : Tendsto u l (𝓝[≠] 0)) (hs : ∀ᶠ i in l, (fun j => g₀ j (γ (u i))) = 0)

include hi hg hc h₀ hu hs in
theorem witness (n : ℕ) :
    ∃ ρ : QuotientRing ι Z n →ₐ[ℝ] RealJet n, Sampled γ ρ := by
  obtain ⟨v,hv⟩ := hc
  let b := Pi.basisFun ℝ ι
  have hb (z : ι → ℝ) : b.equivFunL z = z := by
    change (Pi.basisFun ℝ ι).equivFun z = z
    rw [Pi.basisFun_equivFun]
    rfl
  obtain ⟨a,ha,hr⟩ := exists_arc (chart_zero b hv h₀)
  have he := Realization.stationary hg hv.analyticAt h₀ hu hs
  have hz := (hi.arc hg hv h₀ ha hr).mpr (by simpa only [hb] using he)
  have hc' : HasFPowerSeriesAt γ (Residue.Fixed.chart b v) 0 := by
    have hh : b.equivFunL ∘ γ = γ := funext fun _ => hb _
    exact hh ▸ chart_series b hv
  obtain ⟨ρ,hρ⟩ := stationary_read ha hz n
  refine ⟨ρ,?_⟩
  intro p f hf
  rw [hρ hf,jet]
  apply congrArg (reduction n)
  ext i
  exact (arc_coeff hc' h₀ ha hr hf.1 i).trans (series_at i).symm

include hi hg hZ hc h₀ hu hs in
theorem pair (n : ℕ) :
    ∃ (φ : QuotientRing ι Z (n+1) →ₐ[ℝ] RealJet n)
        (ψ : QuotientRing ι Z (n+2) →ₐ[ℝ] RealJet (n+1)),
      (∀ p, specialize φ p = Jet.project n (specialize ψ p)) ∧ Sampled γ ψ ∧
      ∀ {I : ι → MvPowerSeries ι ℝ} {A : ∀ m, Matrix ι ι (Separated.Quotient Z m)}
        {B : (ι → ℝ) → (ι → ℝ) →L[ℝ] ι → ℝ}, Driven Z I A B →
        (Separated.along (Nat.le_succ n) φ).mapMatrix (A (n+1)) *ᵥ
          (fun j => Jet.dot n (specialize ψ (I j))) =
            fun i => jet n (fun t => velocity B γ t i) := by
  obtain ⟨ρ,hρ⟩ := witness hi hg hc h₀ hu hs (n+1)
  obtain ⟨ψ,hψ⟩ := Network.Flow.Joint.Arc.reindex hZ (Nat.le_succ (n+1)) le_rfl ρ
  refine ⟨(RealJet.project n).comp ρ,ψ,fun t => by rw [hψ]; rfl,?_,?_⟩
  · intro p f hf
    exact (hψ p).trans (hρ hf)
  intro I A B hB
  simp only [hψ]
  exact hρ.vector hc h₀ hB le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Probe
end
