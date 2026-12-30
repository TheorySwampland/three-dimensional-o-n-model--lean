module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Fit.Survey
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Survey.Concentration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Return

/-! Supply a common trail in a joint neighborhood of
the given law for every sufficiently large ternary width. The
auxiliary alphabet may be chosen after the lookup channel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Fit

open MeasureTheory Filter StatisticalMechanics NonGaussian Critical
open Recovery.Letter
open Piece (Row Heights Index)
open Quantize (Plan)
open Recovery.Layer.Band.Tree (grouped combine)
open Recovery.Layer.Match
open Ladder.Cross (Layout)
open Degrade (span Alphabet)
open Lookup.Single (Near)
open UniqueCFT.Report (Law)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {q r n N j k l : ℕ}
    {ε η δ d m b a Δ ξ τ : ℝ} {X : Layout ν δ q r m} {e u v : Tag.Gain}
    {H : Type} [Fintype H] [MeasurableSpace H] [MeasurableSingletonClass H]
    {S : Plan H (volume : Measure (Heights q))}
    {f : Row q r → RealTest} {R : Piece.Vector q r → Law (Alphabet S r)}
    {Φ : LatticeFamily} {ψ : RealTest}

open Stress
open Meet.Restart (joint)
open Stress.Fixed.Construction.Mesh.Root.Block (width)

theorem decompose {g i : ℕ} (hi : g + (N+1) ≤ i) :
    ∃ j ≥ g, tri i = span (span 1 N) j := by
  refine ⟨i-(N+1),by omega,?_⟩
  rw [first_span,Degrade.span_tri,Nat.sub_add_cancel (by omega)]

variable [Nonempty (Alphabet S r)]
    {p : RealTest} {Q : FieldLaw 2} {c : Spacing}

set_option synthInstance.maxSize 1024 in
theorem Setup.supply (h : Setup X S N e u ε d b f R)
    (hν : IsFreeBoundaryState betaChi ν) (hΦ : IsRawField Φ)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν Φ p) (hΔ : ConformalLaw Q Δ)
    (hc : (joint hν Φ p Q c).NeBot) (hψ : Stair.Interior ψ)
    (hη : δ ≤ η/2) (hτ : τ ≤ b)
    (hs : Surveyed ν q r (span 1 N) Δ a ψ e ξ τ) :
    Supply hν hΦ p Q Δ c h.fitted hψ ξ η τ := by
  intro J _ g D B hD
  obtain ⟨_,_,_,_,_,_,hg⟩ := Meet.Restart.Tagged.rate hν
  have hu := (Meet.Restart.Tagged.dimension hν hΦ hp hQ hΔ).2
  let K (n : ℕ) := Lookup.update ψ f g n ((width n:ℝ)^Δ) D 0
  have hq : ∀ᶠ n in atTop, Calm ν Δ (X.root.δ/2) n (K n) := by
    filter_upwards [Survey.quiet hg hD ψ f g (half_pos X.root.positive)] with n hn
    exact fun P hl hz => hn P hl hz
  filter_upwards [tri_top.eventually hq,
    eventually_ge_atTop (X.wide.depth + X.top.W.start + (N+1))] with i hi hi'
  obtain ⟨j,hj,he⟩ := decompose hi'
  rw [he] at hi ⊢
  intro n z θ t t' hle hv hw
  have hpos : 0 < n := (show 0 < 1 from Nat.one_pos).trans_le
    ((span_le 1 N).trans (span_le _ _))
  exact Passage.runs hp hQ hΔ hc e.pos hpos (span_aligned h.aligned j)
    (h.passage hν hΦ hψ hu hη hτ hj hs hi) hle hv hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Fit
end
