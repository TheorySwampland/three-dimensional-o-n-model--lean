module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Fit.Route
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Rate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! At any allowed frequency the small transition cube
can be fixed before choosing the alphabet. Every later ternary cube
inherits alignment and uses the same marker calibration. -/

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

theorem Surveyed.mono (h : Surveyed ν q r n Δ a ψ e ξ τ) (hb : b ≤ τ) :
    Surveyed ν q r n Δ a ψ e ξ b := by
  filter_upwards [h] with l hl A _ P hm
  exact hl ⟨hm.symmetry,hm.marker,hm.near.trans hb⟩

theorem first_span (N : ℕ) : span 1 N = tri (N+1) := Degrade.span_tri 1 N

theorem surveyed {s t : ℕ} (X : Layout ν δ (3^s) (3^t) m)
    (hν : IsFreeBoundaryState betaChi ν) (h₀ : 0 < ψ 0) (hp : ∀ x, 0 ≤ ψ x)
    (Δ : ℝ) (e : Tag.Gain) :
    ∃ ξ₀ > (0:ℝ), ∀ ξ ∈ Set.Ioc (0:ℝ) ξ₀,
    ∃ a : ℝ, ∃ τ > (0:ℝ), ∃ N : ℕ, X.narrow.depth + X.middle.W.start ≤ N ∧
      Cell.Aligned (3^s) (3^t) (span 1 N) ∧
      Surveyed ν (3^s) (3^t) (span 1 N) Δ a ψ e ξ τ := by
  obtain ⟨K,B,D,α,C,hr,hg⟩ := Meet.Restart.Tagged.rate hν
  have he := e.lt.le.trans (half_le_self zero_le_one)
  obtain ⟨ξ₀,hξ₀,h⟩ := Survey.tracks (Δ := Δ) hr hg Current.bounded_twist h₀ hp e.pos
    X.D.test.height X.D.fine.positive e.pos he
  refine ⟨ξ₀,hξ₀,fun ξ hξ => ?_⟩
  obtain ⟨a,_,τ,hτ,l₀,h'⟩ := h ξ hξ.1 hξ.2
  obtain ⟨n,hn⟩ := h'.exists_forall_of_atTop
  let N := max n (max (s+t) (X.narrow.depth + X.middle.W.start))
  have hw : n ≤ span 1 N := by
    rw [first_span]
    exact (le_max_left _ _).trans ((Nat.le_succ N).trans (le_tri _))
  have ha : Cell.Aligned (3^s) (3^t) (span 1 N) := by
    rw [first_span]
    exact Cell.aligned ((le_max_left _ _).trans ((le_max_right _ _).trans (Nat.le_succ N)))
  refine ⟨a,τ,hτ,N,(le_max_right _ _).trans (le_max_right _ _),ha,?_⟩
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop l₀] with l hl hl' A _ P hm j hz k hk
  exact hn _ (hw.trans (span_le _ _)) hl hl' hm (span_aligned ha k) (hz _ (span_mono _ hk))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Fit
end
