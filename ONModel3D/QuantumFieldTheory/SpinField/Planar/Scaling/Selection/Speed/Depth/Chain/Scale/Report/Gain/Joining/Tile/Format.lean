module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Record.Index
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Tile.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Source

/-! All grades and their order are read on a single finite joint
word. A change to one cell preserves the exterior fine letters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

open Finset Reference
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine group grid)
open Meet.Reading (project)
open Critical.Cut (box_subset)
open UniqueCFT.Report (Law)
open Carrier.Balance
open Real (log)
open scoped Classical

namespace Tile

variable {A B U Θ : Type} {m r n R R' : ℕ}

open History (Disclosure Stage grade)
open Draw (Tape Cell)
open Trial (Joint)

variable {b : U → B} {l : List (Stage (Word A m × U))}


variable [Fintype U]

def format (h : combine (8*R) m ≤ 8*R') (l : List (Stage (Word A m × U)))
    (b : U → B) (K : Word A m → Law U) (phase : Θ → Fin l.length → Site) :
    Tape (Sample A U (8*R') (8*R)) Θ A B (Word A m × U) (Extra A m (8*R) (8*R'))
      l.length m R where
  cell i x := (record h x).1 i
  extra x := (record h x).2
  letter x := b x.2
  input x := x.1
  grade := grade l
  phase := phase
  logK x := log ((K x.1).mass x.2)

theorem complete (h : combine (8*R) m ≤ 8*R') (hd : Disclosure (b ∘ Prod.snd) l)
    (K : Word A m → Law U) (phase : Θ → Fin l.length → Site) :
    (format h l b K phase).Complete where
  recover _ _ he hg := hd.recover he hg
  unique _ _ he hg := (record h).injective (Prod.ext (funext hg) he)
  patch x z i := overwrite h x z i

end Tile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
