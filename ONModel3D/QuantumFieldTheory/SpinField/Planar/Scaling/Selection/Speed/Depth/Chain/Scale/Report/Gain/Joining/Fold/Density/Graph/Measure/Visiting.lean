module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Rebase.Overlap

/-! At an admissible depth the reference sample and measured row both come from the same visit. The row family is arbitrary here. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure


open Filter Reference Meet Actual
open Meet.Weight (actual)
open Meet.Resolvent (Sequence)
open Chain.Scale.Report (layers)
open scoped Topology Classical

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℕ} {w J : ℕ → ℝ} {D D' : Detector A X}
    {Z : ℕ → Letters A} {κ : ℝ} {hκ : 0 < κ} (hc : ∀ s, Lower (Z s) κ)
    {hz : ∀ s i, Lower (layers Z s i) κ} {u : ℕ → Row (Test.tests A) X}
    {R : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × Test.Dual A))}

set_option maxHeartbeats 1200000

theorem visiting (h : Label.Exact l (actual w J)
      (Row.base (Test.samples hκ hz) (Row.rows w J u) D') R)
    (hr : Compare.Response l (actual w J)
      (Row.base (Test.samples hκ hz) (Row.rows w J u) D')
      (Test.tests A).mass ((Test.tests A).cylinders.operator D) R) :
    ∀ᶠ s in l, ∀ j : ℕ, j ≤ actual w J s → 1 ≤ actual w J s →
      Lag.Panel.Same (Reconcile.Rebase.chart R s j)
        ((Test.tests A).cylinders.words
          (Row.base (Test.samples hκ hz) (Row.rows w J u) D') R)
        (Lag.Panel.localWords
          (Test.sample (Z (Reconcile.Rebase.visit s j))
            (Reading.positive (hc (Reconcile.Rebase.visit s j)) hκ)).law
          (u (Reconcile.Rebase.visit s j))) s j := by
  filter_upwards [Lag.Panel.edge_words h hr] with s hs j hj hn
  have he := hs j hj hn
  rw [Row.rows,Row.index,ite_eq_left (by simpa using hj :
    (-(j:ℤ)).natAbs ≤ actual w J s)] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure
end
