module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Term.Mask
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Grow

/-! Physical density at one chosen length of the inserted arm. Every inverse and each touched leg are read at their own spheres. The opening order is the order used in the original frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Term

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 1536

open Network MeasureTheory
open Network.Flow (Frame Wide Hulled Sphere Tuning Weight)
open Flow.Room (tag)
open scoped Classical

variable {κ : Type} {F : Frame κ} {p : Hulled} {α : Wide}

open WordJet (Direction)
open PowerSeries (C)

variable [Fintype κ]
    {ι : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {N : Tuning κ} {r : ℕ} {o : F.Tables} {V : Flow.Family → ℝ}
    (s : F.Solvable ι N r o V)

def clamp (F : Frame κ) (G : Matrix κ κ Direction) (q : Pair F) :=
  ∑ i, (∑ j, G j i * C (F.ends.right j q.2)) * C (F.ends.left i q.1)

def side (F : Frame κ) (p : Hulled) : Bool :=
  decide (tag p ∈ F.interior)

def localTime (F : Frame κ) (p : Hulled) :=
  F.octave (F.gate (tag p)).2.val

def armTime (F : Frame κ) (p : Hulled) (l : ℕ) :=
  Time.index F.long (F.octave p.2.2.val) l

def split (F : Frame κ) (Z : Flow.Family → Direction) (G : ℤ → Matrix κ κ Direction)
    (A : Hulled → Direction) : ℕ → Hulled → Direction
  | 0 => A
  | n+1 => fun p => if tag p ∈ F.blocked then
      let D := split F Z G A n
      let b := side F p
      D (dropped F p) -
        ∑ q : Pair F, D (separate F q b p) * Z (opposite F q b p) *
          clamp F (G (localTime F p)) q
    else A p

def touched (F : Frame κ) (p : Hulled) :=
  Flow.sift (Flow.Touches F.protect) p.2 p.1

def unitTime (F : Frame κ) (p : Hulled) (n : ℕ) :=
  F.octave (Flow.slot (touched F p) (Nat.pair n 0)).first - F.octave F.ends.unit.val

def adjust (F : Frame κ) (m : ℕ) (R : ℤ → Direction) (A : Hulled → Direction)
    (p : Hulled) :=
  if count F p = 0 then A p
  else A (altered F m p) * ∏ i ∈ Finset.range (count F p), R (unitTime F p i)

def raw (Z : Flow.Family → Direction) (G : ℤ → Matrix κ κ Direction)
    (R : ℤ → Direction) (l : ℕ) (i : ι) : Hulled → Direction :=
  adjust F N.finer R (split F Z G
    (fun p => ∑ c, C (s.spread (c,i)) *
      Limb.grow F Z (fun _ => G (armTime F p l)) p.1 p.2 l c) N.depth)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Term
end
