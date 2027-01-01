module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Seed.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Seed.Paid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Seed.Jet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Seed.Sum

/-! A homogeneous fixed source produces a balanced full series.
Each support is tested at the original chart width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Seed

open Finset
open scoped Classical

open Network Network.Flow Acceleration
open Recovery.Letter.Restart.Symmetry (Group3 site)
open Network.Eliminate (low)
open Calibration.High (Supply)
open Acceleration.Bundle (Sheet)
open Acceleration.Euclidean (Operations seed beginData)
open Precision.Count (Connected)
open Acceleration.Menu (Signal)
open Acceleration.Menu (Column)

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u r : ℝ} [FiniteDimensional ℝ (low Q Δ p)] {η θ : Wide}
    (X₀ : Supply κ Q Δ p d u η)
    {a m : ℕ} {H δ C σ T q : ℝ} {j i b k : ℕ} {A : Type} [Fintype A]
    {s : Signal A X₀.F u Δ σ} {h : Slot.Room X₀.F u θ (X₀.F.ratio.val^3)}
    {hw : η.val ≤ θ.val}
    (z : Acceleration.Menu.Column X₀ s h hw r m j i b k C T)
    (p₀ : Cluster.Scheme X₀.F u r H δ m a)
    (o : Operations X₀.F r H δ η θ C)

theorem run (ho : Symmetric o) (hq : 1 ≤ q) (t : ℝ) (v : Sheet Site (low Q Δ p))
    (hc : ∀ (g : Group3) (i j : Site), Paired θ g
      ((Acceleration.Euclidean.source X₀ z p₀).column i v) ((Acceleration.Euclidean.source X₀ z p₀).column j v)) :
    Balanced η (q^2) ((Acceleration.Euclidean.seed X₀ z p₀ o hq).series.run t v) := by
  apply expansion
  intro n g X Y e _
  have he := connected_iff (H := H) e
  change Paired η g ((beginData X₀ z p₀ o).terms X n _) ((beginData X₀ z p₀ o).terms Y n _)
  by_cases hx : Connected H X
  · have hy := he.mpr hx
    rw [Acceleration.Bundle.StartData.terms,Acceleration.Bundle.StartData.terms,
      dite_eq_left (show (beginData X₀ z p₀ o).keep X from hx),
      dite_eq_left (show (beginData X₀ z p₀ o).keep Y from hy)]
    exact ((ho g X Y e hx hy).series (Acceleration.Euclidean.source X₀ z p₀) e
      (source _ (hc g) e) n t).extend p₀.room
  rw [Acceleration.Bundle.StartData.terms,Acceleration.Bundle.StartData.terms,
    dite_eq_right (show ¬ (beginData X₀ z p₀ o).keep X from hx),
    dite_eq_right (show ¬ (beginData X₀ z p₀ o).keep Y from mt he.mp hx)]
  exact paired_zero

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Seed
end
