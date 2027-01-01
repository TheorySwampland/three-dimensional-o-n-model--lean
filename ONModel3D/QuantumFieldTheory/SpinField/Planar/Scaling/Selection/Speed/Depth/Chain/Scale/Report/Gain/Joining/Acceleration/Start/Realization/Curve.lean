module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Graph
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Sequence

/-! Read the coefficient of the real derivative of an arbitrary mixed graph. Every order uses one pair of adjacent stationary jets for the entire family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization

open Network Network.Flow
open Network.Flow.Mark (Book Space token gram)
open Network.Flow.Grade (Physical Realizes matrixAt dualAt)
open Spherical
open Spherical.Mixed (Graph)
open Speed.Depth.Radial.Magnetic.Word
open Filter
open scoped Classical Topology

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq ι]
    {Z : ι → MvPowerSeries ι ℝ} {F : Frame κ}
    {L : Space (MvPowerSeries ι ℝ) →ₗ[MvPowerSeries ι ℝ] MvPowerSeries ι ℝ}
    {U : (ι → ℝ) → Space ℝ →ₗ[ℝ] ℝ}
    {D : Module.End (MvPowerSeries ι ℝ) (κ → MvPowerSeries ι ℝ)}
    (b : Book κ) (h : Physical Z L U) (hu : IsUnit (matrixAt F U 0))
    (hd : ∀ y, gram F L (D y) = y)

open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing complexSeries)
open Letter.Period.Magnetic.Germ (specialize)
open Shield.Frontier.Letter.Activation.Record.Arc (coeff)
open Letter.Stationary (Generates)
open Residue (Expands)

variable {τ : Type} [Fintype τ] {g : τ → (ι → ℝ) → ℝ}
    {I : Type*} {l : Filter I} [l.NeBot] {u : I → ℝ}
    {c : ℝ → ι → ℝ}
    (hi : Generates (fun i => complexSeries ι (Z i)) g)
    (hg : ∀ i, AnalyticAt ℝ (g i) 0) (hZ : ∀ i, MvPowerSeries.constantCoeff (Z i) = 0)
    (hc : AnalyticAt ℝ c 0) (h₀ : c 0 = 0)
    (ht : Tendsto u l (𝓝[≠] 0)) (hs : ∀ᶠ i in l, (fun j => g j (c (u i))) = 0)

def row (b : Book κ) (F : Frame κ) (U : (ι → ℝ) → Space ℝ →ₗ[ℝ] ℝ)
    (c : ℝ → ι → ℝ) (v : Graph) (w : Atlas.Space) (n : ℕ) :=
  ((n+1:ℕ):ℝ) * coeff 0 (scalar b F U v w ∘ c) (n+1)

include h hu

include hc h₀ in
theorem path (v : Graph) (w : Atlas.Space) :
    AnalyticAt ℝ (scalar b F U v w ∘ c) 0 :=
  ((common b h hu).self_of_nhds v w).comp_of_eq hc h₀

include hc h₀ in
theorem expands (v : Graph) (w : Atlas.Space) :
    Expands (deriv (scalar b F U v w ∘ c)) (row b F U c v w) := by
  have hh := Shield.Frontier.Letter.Activation.Record.Arc.derivative (path b h hu hc h₀ v w)
  simpa only [Expands,row,zero_add,nsmul_eq_mul] using hh

include hc h₀ in
theorem response (v : Graph) (w : Atlas.Space) {R : ℝ → ℝ}
    (he : Expands R (row b F U c v w)) :
    ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt (scalar b F U v w ∘ c) (R t) t := by
  filter_upwards [(path b h hu hc h₀ v w).eventually_analyticAt,he,
    expands b h hu hc h₀ v w] with t ha ht hh
  rw [ht.unique hh]
  exact ha.differentiableAt.hasDerivAt

include hd hi hg hZ hc h₀ ht hs in
theorem simultaneous (n : ℕ) :
    ∃ (φ : QuotientRing ι Z n →ₐ[ℝ] RealJet n)
        (ψ : QuotientRing ι Z (n+1) →ₐ[ℝ] RealJet (n+1)),
      (∀ p, specialize φ p = Jet.project n (specialize ψ p)) ∧
      ∀ (v : Graph) (w : Atlas.Space), top n (Jet.dot n (specialize ψ (v.value w b L D F))) =
        row b F U c v w n := by
  obtain ⟨φ,ψ,hφ,hψ⟩ := sequence hi hg hZ hc h₀ ht hs n
  exact ⟨φ,ψ,hφ,fun v w => hψ (graph b h hu hd v w)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization
end
