module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Cubic.Exact.Open
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Cubic.Exact.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Group.Pattern

/-! The direct and reflected template vectors include their short reference
units before the signed action. The affine center belongs to the chain label. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic.Exact

open Network Diagram WordJet PowerSeries Finset
open Network.Flow (Pattern)
open Network.Flow.Mark (Book)
open Network.Eliminate (Label turned)
open Recovery.Letter.Restart.Symmetry (Group3)
open Letter.Packet.Field.Annulus
open scoped Classical

variable {s s' : Shape} {x : Data s} {y : Data s'} {a : Group3}
    (p : Motion a x y) {κ : Type} (b : Book κ)

def positions (i : Chain s) (j : ℕ) (v : Flow.Pattern) : Multiset (Cut.Atom s) :=
  (univ : Finset (Fin v.size)).val.map fun l => .inr (i,j,v.point l,v.color l)

def tile (i : Chain s) (j : ℕ) (v : Flow.Pattern) : AlgebraAt s :=
  AddMonoidAlgebra.single (positions i j v) 1

def front (i : Chain s) (j : ℕ) (w : Label b.lo b.hi) : AlgebraAt s :=
  C ((Pattern.direct w).stripUnit b.base b.unit) • tile i j (Pattern.direct w)

def rear (i : Chain s) (j : ℕ) (w : Mobius.Table.Outside) : AlgebraAt s :=
  C (Pattern.reflectFactor w b.base * (Pattern.inverted w).stripUnit b.base b.unit) •
    tile i j (Pattern.inverted w)

theorem carry_tile (i : Chain s) (j : ℕ) (v : Flow.Pattern) :
    carry p (tile i j v) = C (Symmetry.factor a.2 v.color) •
      tile (p.ring i) j (Flow.Mark.Group.pattern a v) := by
  rw [tile,carry_word,tile,factor,positions,positions,Multiset.map_map,Multiset.map_map]
  rfl

theorem carry_front (i : Chain s) (j : ℕ) (w : Label b.lo b.hi) :
    carry p (front b i j w) = C (Symmetry.factor a.2 w.val.label) •
      front b (p.ring i) j (turned a w) := by
  rw [front,front,map_smul,carry_tile,Flow.Mark.Group.pattern_direct,smul_comm]
  rfl

theorem carry_rear (i : Chain s) (j : ℕ) (w : Mobius.Table.Outside) :
    carry p (rear b i j w) = C (Symmetry.factor a.2 w.val.label) •
      rear b (p.ring i) j (turned a w) := by
  rw [rear,rear,map_smul,carry_tile,Flow.Mark.Group.pattern_inverted,Flow.Mark.Group.reflect,
    smul_comm]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic.Exact
end
