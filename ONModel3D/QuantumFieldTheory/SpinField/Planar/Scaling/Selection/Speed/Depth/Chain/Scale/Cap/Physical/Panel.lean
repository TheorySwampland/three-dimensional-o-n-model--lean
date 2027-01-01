module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Linked
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change.Unique
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Group.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Cubic.System

/-! The actual averaged lists give the invariant marked panel.
Simplicity holds at every positive integral power of the period. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical

open Critical Network
open Eliminate (low Label realize)
open Mobius.Table (Outside)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open Network.Flow (Response Wide)
open Flow.Slot (table)

variable {Q : FieldLaw 2} {Δ A : ℝ} {R : Spacing} {κ ι : Type} [Fintype κ] [Fintype ι]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [FiniteDimensional ℝ (low Q Δ 44)] {r b l j : ℕ}
    {s : Flow.Spectrum Q Δ} {e : OrthonormalBasis κ ℝ (low Q Δ 44)}
    {u : OrthonormalBasis ι ℝ (sector s.system s.orthogonal 44)}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen s.system s.orthogonal 3)}
    {c : κ → Label (R.val/32) (R.val/16) →₀ ℝ} {d : κ → Outside →₀ ℝ}
    (f : Template s e u y R A b j (Eliminate.averaged s.system s.orthogonal e c)
      (Eliminate.averaged s.system s.orthogonal e d))

open Letter.Period Letter.Period.Magnetic
open Flow.Mark (Trace Linked panel gram)
open Flow.Mark.Group (coeff action panel_column panel_row)
open Flow.Joint.Change (weightedPanel kernelMatrix realArray)
open Flow.Slot (Room Placement Local)
open Recovery.Letter.Restart.Symmetry (Group3)
open scoped Matrix

variable {J : Type} [CommRing J] [Algebra ℝ J] {L : Flow.Mark.Space J →ₗ[J] J}
    {D : Module.End J (κ → J)}

set_option maxHeartbeats 1100000 in
theorem Template.closed (hd : ∀ x, gram f.frame L (D x) = x)
    (hL : ∀ g x, L (action J g x) = L x) :
    let a := panel f.frame L D hd
    let P := coeff J (Flow.Invariant.fold s e u)
    let S := coeff J (Flow.Invariant.spread s e u)
    Pole.Enclosed a S P ∧ ∀ x g, action J g (a.F (S *ᵥ x)) = a.F (S *ᵥ x) := by
  refine ⟨fun x n => ?_,fun x g => ?_⟩
  · exact panel_row s e u (b := f.book) (F := f.frame) f.book_ends
      (c := c) (d := d) rfl rfl hd hL n x
  exact panel_column s e u (b := f.book) (F := f.frame) f.book_ends (c := c) rfl hd x g

variable {q : ℝ} {w : Wide} (h : Room f.frame q w (f.frame.ratio.val^3)) (p : Placement f.frame q)
    {σ : Type} [Fintype σ] [DecidableEq σ] {x : (σ → ℝ) → Table.Map f.frame.Tone}
    (hx : AnalyticAt ℝ x 0) (hx₀ : x 0 = f.frame.slice (table f.result) w.width)
    (Z : σ → MvPowerSeries σ ℝ) (M : ℕ) (hz : ∀ i, MvPowerSeries.constantCoeff (Z i) = 0)

local notation "Q₀" => Separated.Quotient Z M

set_option maxHeartbeats 1300000 in
include h hx hx₀ in
theorem Template.simple {L : Flow.Mark.Space Q₀ →ₗ[Q₀] Q₀} {B : Module.End Q₀ (κ → Q₀)}
    {hd : ∀ y, gram (J := Q₀) f.frame L (B y) = y}
    {O : Flow.Family} {U : Local f.frame q → Flow.Mark.Space Q₀}
    {φ : Flow.Mark.Space Q₀ →ₗ[Q₀] Q₀}
    (hb : Linked (J := Q₀) L p (panel (J := Q₀) f.frame L B hd)
      ((Trace.jet Z M).diagram (table f.result) w x) U O φ) {n : ℕ} (hp : n ≠ 0) :
    let a := weightedPanel (R := Q₀) (panel (J := Q₀) f.frame L B hd) (f.frame.ratio.val^3)
    let Y := kernelMatrix (R := Q₀) a (realArray Z M (Flow.Invariant.fold s e u))
      (realArray Z M (Flow.Invariant.spread s e u))
    Pole.Simple (fun n => Pole.realMatrix (J := Q₀) (Separated.residue hz) (Y n))
      (Pole.realMatrix (J := Q₀) (Separated.residue hz) (realArray Z M f.result.data.project)) n := by
  have hs := Flow.Invariant.slice s e u (one_lt_pow₀ f.frame.period_gt f.frame.long_pos)
    (Eliminate.realize_turn s.system s.orthogonal e c)
    (Eliminate.realize_turn s.system s.orthogonal e d)
  exact Flow.Joint.Change.simple f.result hs h p hx hx₀ Z M hz hb hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
