module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Orbit.Selection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Orbit.Space
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Seed.Run
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Menu

/-! The true reverse insertion respects spatially covariant low data, including nonconstant inputs at the boundary of the selected cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn

open Network Network.Flow Acceleration
open Network.Eliminate (low bandTurn)
open Recovery.Letter.Restart.Symmetry (Group3 site)
open Calibration.High (Supply)
open Acceleration.Bundle (Activity Sheet)
open Acceleration.Menu (Column Signal)
open Acceleration.Euclidean (Operations source beginData)
open Calibration.Symmetry
open Precision.Count (Connected)
open Critical
open scoped Classical

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u r : ℝ} [FiniteDimensional ℝ (low Q Δ p)] {η θ : Wide}
    {sp : Spectrum Q Δ} {X₀ : Supply κ Q Δ p d u η}
    {a m : ℕ} {H δ C σ T q : ℝ} {j i b k : ℕ} {A : Type} [Fintype A]
    {s : Signal A X₀.F u Δ σ} {h : Slot.Room X₀.F u θ (X₀.F.ratio.val^3)}
    {hw : η.val ≤ θ.val}
    {z : Column X₀ s h hw r m j i b k C T}
    {ρ : Group3 →* Equiv.Perm A} (he : Equivariant sp X₀ z ρ)

local notation "L" => low Q Δ p
local notation "τ" => bandTurn sp.system sp.orthogonal

variable (g : Cluster.Scheme X₀.F u r H δ m a) (o : Operations X₀.F r H δ η θ C)
include he

theorem Equivariant.menu (σ : Group3) (v : L) :
    Same η (Cube.push σ (z.Y.J v)) (z.Y.J (τ σ v)) := by
  rw [z.price,z.price]
  have hi := Seed.paired_drop hw (he.source σ v)
  exact (hi.includeCell (z.size.allow X₀.h) (Finset.Subset.refl {0}) (Finset.Subset.refl {0})).slot

theorem Equivariant.entry (ho : Seed.Symmetric o) (hq : 1 ≤ q) (t : ℝ)
    {v : Sheet Site L} (hv : v ∈ covariantInput sp p) :
    (Euclidean.seed X₀ z g o hq).series.run t v ∈ covariantGraph X₀.F u r (q^2) η := by
  apply Seed.expansion
  intro n σ X Y e _
  have hh := Seed.connected_iff (H := H) e
  change Paired η σ ((beginData X₀ z g o).terms X n _) ((beginData X₀ z g o).terms Y n _)
  by_cases hx : Connected H X
  · have hy := hh.mpr hx
    rw [Bundle.StartData.terms,Bundle.StartData.terms,
      dite_eq_left (show (beginData X₀ z g o).keep X from hx),
      dite_eq_left (show (beginData X₀ z g o).keep Y from hy)]
    have ht (x : Site) : Paired θ σ ((Euclidean.source X₀ z g).column x v)
        ((Euclidean.source X₀ z g).column (site σ.1 x) v) := by
      change Paired θ σ (z.source (v x)) (z.source (v (site σ.1 x)))
      rw [hv σ x]
      exact he.source _ _
    exact ((ho σ X Y e hx hy).series (Euclidean.source X₀ z g) e (source_at _ ht e) n t).extend g.room
  rw [Bundle.StartData.terms,Bundle.StartData.terms,
    dite_eq_right (show ¬ (beginData X₀ z g o).keep X from hx),
    dite_eq_right (show ¬ (beginData X₀ z g o).keep Y from mt hh.mp hx)]
  exact paired_zero

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn
end
