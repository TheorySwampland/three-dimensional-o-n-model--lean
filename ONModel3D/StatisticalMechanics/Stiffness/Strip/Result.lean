module

public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Slab
public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Transport
public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Short
public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Average
public import ONModel3D.StatisticalMechanics.Stiffness.Shell.Result
public import ONModel3D.StatisticalMechanics.Stiffness.Color.Result
public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Result

/-! The balanced potential of an aligned phase: moments, closeness to the potential,
the transport identity, small averages over distant tiles and a small mean square
in distant slabs, continuity/balance.md and continuity/variable.md sections 3 and 4. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip

open Filter MeasureTheory
open Color
open Mark (Axes)
open Stiffness.Compact (bulk sample)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Topology

variable {N : ℕ+} {β : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The results on the balanced potential for every aligned phase and every source. -/
theorem hasBalance (hβ : 0 < β) (hν : IsPhase β ν) : ∀ E : Axes N, IsAligned E ν → ∀ L : ℕ, 1 ≤ L →
    ∃ (n : ℕ) (c d₀ : ℝ), 1 ≤ n ∧ HasBalance β E ν n c d₀ L := by
  intro E ha L hL
  obtain ⟨n, hn4, hs⟩ := Span.exists_span hβ hν ha
  have hn : 1 ≤ n := by omega
  obtain ⟨t, -, hr, hreg⟩ := exists_regular hβ hν ha
  have hb := Walk.hasPotentialBounds hβ hν ha hr
  have hdecay := (Shell.hasShells hβ hν ha hs hr).decay
  have hcov := (Span.hasDecay hβ hν ha).1
  have htail := (Retain.hasPowerTail hβ hν ha).1
  obtain ⟨c, d₀, hc, hd, h1, h2⟩ := exists_level hβ hν ha hs hn hL
  have hmom : HasMoments β E ν n c d₀ L := hasMoments hβ.le hn hb.moments
  have hmean : SmallMeans β E ν n c d₀ L := smallMeans hβ.le hν hL hc hd hs hcov hdecay
  have hkept := exists_kept_bound hβ hν ha hn hs hr hreg hdecay hmean hmom
  have hspeed := exists_speed_bound hβ hν ha hn hL hb.arrives hmom hkept
  exact ⟨n, c, d₀, hn, {
    measurable := measurable_balanced hβ.le E hn c d₀ L
    bounded := exists_balanced_bound hβ.le E n c d₀ L
    moment := hmom
    close := isClose hβ.le hn hb.moments h1 h2
    transport := transportsBalanced hβ hν ha hn hL hc hd hs hb.moments hcov htail
      (Color.transports hβ hν ha) h1 h2
    short := shortDecay hβ.le hn hcov
    average := hmean
    slab := smallSlabs hβ.le hn hmom hspeed }⟩

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip
end
