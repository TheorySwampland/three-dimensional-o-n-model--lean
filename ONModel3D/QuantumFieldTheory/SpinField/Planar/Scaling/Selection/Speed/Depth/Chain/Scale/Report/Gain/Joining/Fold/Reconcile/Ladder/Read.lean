module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Location.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Moment.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Dynamic.Bridge

/-! Read the unweighted terminal product for one pair of book labels. The same formula covers a moving Gram entry and a complete bridge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Ladder

open Network Network.Flow WordJet TreeJet Finset PowerSeries
open Critical (Spacing)
open Flow.Mark (Book)
open Relay.Restore (positions)
open QFTInfra.Foundation (Point radius)
open scoped Classical

variable {κ Ω : Type} [Fintype κ] {b : Book κ} {F : Frame κ}

open Critical Reference
open Relay.Layout (level mark Readout)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Stress.Insertion.Radial (Word)

variable {A : Type} [Fintype A] {m N j B n i : ℕ} {R ρ r : Spacing} {ε : ℝ}
    {K : Channel (width m) A} {p : Site}
    (h : Relay.Layout.Context K N j B n p R ρ F b ε r)
    (Q : Model (↥(Relay.Layout.domain m j) → A))
    (f : ℕ → Readout A Direction m N j ρ) (g : ℕ → Readout A ℝ m N j ρ)

open Flow.Mark (Leg Space)
open Flow.Slot (shrinkBy)
open Reconcile.Endpoint (measured read)
open Location (assign known)
variable [DecidableEq κ] {d a : Spacing} {l : ℕ}

local notation "S" => h.system Q f g
local notation "Y" => Fin F.ends.count
local notation "P" => Endpoint.length F

def raw (i l : ℕ) (u v : Y) : Direction :=
  Q.law (Endpoint.read (measured h f (i+l)) (F.ends.outer u) *
    (h.system Q f g).transfer (i+1) (i+l) (Endpoint.read (measured h f i) (F.ends.inner v)))

def reader (d : Spacing) (other : Multiset Network.Flow.Mark.Leg → Direction) : Space Direction →ₗ[Direction] Direction :=
  Cut.Free.functional (Moment.choose (known F b d r n) (assign F b d r n (measured h f))
    (P+P) Q other)

omit [DecidableEq κ] in
theorem exact_reader (d : Spacing) (other : Multiset Network.Flow.Mark.Leg → Direction) :
    Moment.Exact (known F b d r n) (assign F b d r n (measured h f)) (P+P) Q (reader h Q f d other) :=
  Moment.recover other

set_option maxHeartbeats 1200000 in
theorem opened (hf : Fit F) (he : F.ends = b.ends) (hi : i+l ≤ n)
    (ha : d * Relay.Layout.level F.ratio r i = a) (other : Multiset Network.Flow.Mark.Leg → Direction) (u v : Y) :
    let L := reader h Q f d other
    L (Dynamic.state b L (Dynamic.dual b L) F (shrinkBy a (F.bridge u v l))) =
      raw h Q f g i l u v := by
  intro L
  have hp : Moment.Exact (known F b d r n) (assign F b d r n (measured h f)) (P+P) (S).law L :=
    exact_reader h Q f d other
  have hx := Location.inner (V := measured h f) he (show i ≤ n by omega) ha v
  unfold raw
  cases l with
  | zero =>
    rw [Dynamic.bottom b L _ hf,Nat.add_zero,(S).transfer_empty (Nat.le_succ i),LinearMap.id_apply]
    exact hp.pair (Location.outer he hi ha u) hx
  | succ l =>
    have hi' : i+1+l ≤ n := by omega
    rw [Dynamic.bridge b L _ hf,show i+(l+1) = i+1+l by omega]
    refine Moment.close hp (Location.top he hi' ha u) hx ?_
    intro j hj
    rw [Location.middle ha]
    exact Location.wall h Q f g he d (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Ladder
end
