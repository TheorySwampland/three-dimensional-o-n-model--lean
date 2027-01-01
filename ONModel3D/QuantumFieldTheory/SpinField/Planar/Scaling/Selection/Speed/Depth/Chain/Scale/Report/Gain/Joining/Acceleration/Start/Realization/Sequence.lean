module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Line
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! Pass from the accumulating real stationary samples to one arc which reads every differentiated physical observable in the shared detector coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization

open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing complexSeries)
open Letter.Period.Magnetic.Germ (specialize)
open Terminal (Arc readJet readJet_local)
open Selection.Valuation (reduction reduction_zero reduction_surjective dot_reduction)
open Filter
open scoped Classical Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {Z : ι → MvPowerSeries ι ℝ} {n m : ℕ}
    {p : MvPowerSeries ι ℝ} {f : (ι → ℝ) → ℝ}

open Network.Flow.Grade (Realizes)
open Residue.Fixed (Represents)
open Residue (Expands)
open Shield.Frontier.Letter.Activation.Record.Arc (coeff)
variable {c : ℝ → ι → ℝ} {v : FormalMultilinearSeries ℝ ℝ (ι → ℝ)}
    {a : Arc ι}

open Residue.Fixed (chart chart_series chart_zero exists_arc)
open Letter.Stationary (Generates)

variable {τ : Type} [Fintype τ] {g : τ → (ι → ℝ) → ℝ}
    {I : Type*} {l : Filter I} [l.NeBot] {u : I → ℝ}
    (hi : Generates (fun i => complexSeries ι (Z i)) g)
    (hg : ∀ i, AnalyticAt ℝ (g i) 0) (hZ : ∀ i, MvPowerSeries.constantCoeff (Z i) = 0)
    (hc : AnalyticAt ℝ c 0) (h₀ : c 0 = 0)
    (hu : Tendsto u l (𝓝[≠] 0)) (hs : ∀ᶠ i in l, (fun j => g j (c (u i))) = 0)

omit [DecidableEq ι] in
include hg hc h₀ hu hs in
theorem stationary : ∀ᶠ t in 𝓝 (0:ℝ), (fun j => g j (c t)) = 0 := by
  have he (j) : (g j ∘ c) =ᶠ[𝓝 (0:ℝ)] (fun _ => 0) := by
    apply (((hg j).comp_of_eq hc h₀).frequently_eq_iff_eventually_eq
      (analyticAt_const (v := (0:ℝ)))).mp
    exact hu.frequently (hs.mono fun _ hi => congrFun hi j).frequently
  exact (eventually_all.mpr he).mono fun _ h => funext h

include hi hg hZ hc h₀ hu hs in
theorem sequence (n : ℕ) :
    ∃ (φ : QuotientRing ι Z n →ₐ[ℝ] RealJet n)
        (ψ : QuotientRing ι Z (n+1) →ₐ[ℝ] RealJet (n+1)),
      (∀ p, specialize φ p = Jet.project n (specialize ψ p)) ∧
      ∀ {p : MvPowerSeries ι ℝ} {f : (ι → ℝ) → ℝ}, Realizes Z p f →
        top n (Jet.dot n (specialize ψ p)) = ((n+1:ℕ):ℝ) * coeff 0 (f ∘ c) (n+1) := by
  obtain ⟨v,hv⟩ := hc
  let b := Pi.basisFun ℝ ι
  have hb (z : ι → ℝ) : b.equivFunL z = z := by
    change (Pi.basisFun ℝ ι).equivFun z = z
    rw [Pi.basisFun_equivFun]
    rfl
  obtain ⟨a,ha,hr⟩ := exists_arc (chart_zero b hv h₀)
  have he := stationary hg hv.analyticAt h₀ hu hs
  have hz := (hi.arc hg hv h₀ ha hr).mpr (by simpa only [hb] using he)
  have hc' : HasFPowerSeriesAt c (Residue.Fixed.chart b v) 0 := by
    have hh : b.equivFunL ∘ c = c := funext fun _ => hb _
    exact hh ▸ chart_series b hv
  exact along hc' h₀ ha hr hz hZ n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization
end
