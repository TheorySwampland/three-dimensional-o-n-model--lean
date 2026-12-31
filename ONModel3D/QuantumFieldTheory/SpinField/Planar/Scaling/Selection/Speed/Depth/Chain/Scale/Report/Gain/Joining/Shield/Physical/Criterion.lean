module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Local
import Mathlib.Tactic.NormNum

/-! The price-free test on an inner rim controls the baseline used
when all private kernels of a graded upper probe are restored.
The condition on the sensor refers to the same spin window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open MeasureTheory StatisticalMechanics NonGaussian Reference Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)

namespace Physical

variable {B U : Type} [Fintype B] [Fintype U] {m : ℕ}
    [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U}
    {L : Experiment.Layout m}
    {A P S : Finset L.Index} {r r' : Experiment.Rows L B}
    {t : Balance.Track B ρ J b G}

open Experiment (PricesAt)
open Real (exp)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Z : Finset Site}
    {k : ℕ} {p : PricesAt B m Z} {D : Finset ↥Z} {χ δ C : ℝ}
    {hν : IsFreeBoundaryState betaChi ν}

attribute [local instance 2000] indexDecidable stopDecidable
attribute [local instance] initialProbability priceProbability

open Layer (Sensor Spot)

variable {s : List (History.Stage (Word B m × U))} {q : Spot L s.length}
    {σ : Sensor L} {a : ℕ} {W : Finset Site} {ε : ℝ}
    [MeasurableSpace.CountableOrCountablyGenerated
      (Pattern 2 L.region × L.State B U) (Pattern 2 L.region × L.State B U)]

theorem criterion (hh : q.Above a) (h : Inner q σ b W P) (hm : Sensor.Reads σ r)
    (hr : (∫ x, rimCost (Inner.probe q σ b ((restore r ∅ ρ.kernel).restart t p k hν).base W) x
      ∂((restore r ∅ ρ.kernel).restart t p k hν).base.law) ≤ ε) :
    baseline hν t r p k σ s q ≤ 2*ε := by
  let w : Raw.Weight L.region (L.State B U) := ((restore r ∅ ρ.kernel).restart t p k hν).base
  have : IsProbabilityMeasure w.law := ((restore r ∅ ρ.kernel).restart t p k hν).base_prob
  have hf := Sensor.feeds (restore r ∅ ρ.kernel) t (σ := σ) hm
  have hl := h.mean (w := w) hν hf (Sensor.base (restore r ∅ ρ.kernel) t p hν k)
  exact (table_cost (σ := σ) (b := b) (w := w) hh).trans
    (mul_le_mul_of_nonneg_left (hl.trans hr) (by norm_num))

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
