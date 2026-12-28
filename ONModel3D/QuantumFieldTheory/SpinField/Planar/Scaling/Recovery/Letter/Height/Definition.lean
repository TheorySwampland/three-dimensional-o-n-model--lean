module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Window.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Pulse.End
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Pulse.Layout

/-! Independent height cells for a single near block. Cells on the
two sides of the middle gap carry disjoint groups of coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Height

open MeasureTheory Filter StatisticalMechanics Critical NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Scaling.Equator.Window
open Letter.Window (Near)
open scoped ENNReal

variable {I : Type} [Fintype I] [DecidableEq I]

def targets (C : Near × I → Finset Site) (tag : Near × I → Bool) (b : Bool) :=
  (Finset.univ.filter (fun i => tag i = b)).biUnion C
def panel (C : Near × I → Finset Site) (tag : Near × I → Bool)
    (m : ℝ) (e : Near → I → unitInterval) (b : Bool) : Ramp.Panel where
  support := targets C tag b
  weight x := ∑ i : Near × I, if x ∈ C i then m * (1+(e i.1 i.2 : ℝ)) else 0
structure Test (n : ℕ) (c : Site) (L : ℕ) (v : Site)
    (C : Near × I → Finset Site) (tag : Near × I → Bool) : Prop where
  cells : Pairwise fun i j => Disjoint (C i) (C j)
  cover : Finset.univ.biUnion C = Block.ball c L v 3
  small : ∀ i, ∀ x ∈ C i, ∀ z ∈ C i, ‖x-z‖ ≤ Block.Band.margin n * Block.width L / 3
  side : ∀ (b : Bool) (k : Fin n) (x : Site),
    Block.Band.main (Block.center c L v) (Block.width L) b k x →
      ∀ i, x ∈ C i → tag i = b

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Height
end
