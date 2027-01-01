module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Act
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change.Dual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change.Recursion

/-! Identify each analytic inverse entry by sampling its matrix column. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Physical

open Network Network.Flow Network.Flow.Joint Network.Flow.Joint.Density
open Network.Flow.Mark (Trace Book)
open Letter.Period
open Filter
open scoped Topology Classical

variable {κ τ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype τ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ]
    {F : Network.Flow.Frame κ} {o : F.Tables} {r : ℕ} {N : Tuning κ} {V : Family → ℝ}
    (G : F.Solvable τ N r o V) {η : Wide}
    {x : (Fin r → ℝ) → Table.Map F.Tone}
    (Z : Fin r → MvPowerSeries (Fin r) ℝ) (M : ℕ)
    (hx : AnalyticAt ℝ x 0) (h₀ : x 0 = F.slice o η.width)


include hx h₀

set_option maxHeartbeats 1200000 in
theorem twin_read {D : Module.End (Separated.Quotient Z M) (κ → Separated.Quotient Z M)}
    (hd : Slot.Grid.block Z M (Change.dual G η ∘ x) = D) (i j : κ) :
    read o η x Z M G.twin (i,j) = Book.entry D i j := by
  rw [← hd,Book.entry,← Change.sampled_single Z M j,← Slot.Grid.sample_block Z M
    ((Change.dual_analytic G η).comp_of_eq hx h₀) analyticAt_const]
  have ht := hx.continuousAt.tendsto
  rw [h₀] at ht
  apply Slot.Grid.congr
  filter_upwards [ht.eventually (Slot.sampled_entry η G.twin rfl)] with z hz
  change _ = Change.dual G η (x z) (Pi.single j 1) i
  rw [← Change.concrete_entry,Change.dual,entry_matrix]
  exact (hz (i,j)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Physical
