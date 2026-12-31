module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Clip.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Wide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Lattice

/-! All auxiliary readings used in a clipped comparison. The
additional sets depend on the latitude and the cutting exponent,
but no part of their definition depends on the reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Clip

open Set Real
open Bow.Fan (Chart)
open Latitude (widths belt)

abbrev Region := ℝ × ℝ → Set ℂ
abbrev Family := ℝ → Chart

def atStep (p : Chart → ℝ → ℂ) (w : ℝ) (g : Family) (S : Region) : Region :=
  fun z => partialCut w (g z.1) (p (g z.1)) (fun r => S (z.1,r)) z.2

def first (w : ℝ) (g : Family) (S : Region) := atStep Chart.start w g S
def last (w : ℝ) (g : Family) (S : Region) := atStep Chart.finish w g (first w g S)

def notes (t : ℝ × ℝ → ℝ) (w : ℝ) (g : Family) (S : Region) : Prop :=
  Listed t S ∧ Listed t (first w g S) ∧ Listed t (last w g S) ∧
    Listed t (fun z => S z ∩ first w g S z) ∧
    Listed t (fun z => first w g S z ∩ last w g S z)

def Labels (t : ℝ × ℝ → ℝ) (w : ℝ) (g : Family) (X Y : Region) :=
  notes t w g X ∧ notes t w g Y ∧ notes t w g (fun z => X z ∩ Y z) ∧
    notes t w g (fun z => X z ∪ Y z)

theorem require_notes (w : ℝ) (g : Family) (S : Region) :
    Requires fun t => notes t w g S :=
  (Requires.listed _).and ((Requires.listed _).and ((Requires.listed _).and
    ((Requires.listed _).and (Requires.listed _))))

theorem require_labels (w : ℝ) (g : Family) (X Y : Region) :
    Requires fun t => Labels t w g X Y :=
  (require_notes _ _ _).and ((require_notes _ _ _).and
    ((require_notes _ _ _).and (require_notes _ _ _)))

def All (C β w l : ℝ) (g : Family) (X Y : Region) :=
  ∀ θ ∈ belt, Setup C θ β w l (g θ) (fun r => X (θ,r)) (fun r => Y (θ,r))

def Broad (g : Family) :=
  ∀ θ ∈ belt, Fan.Wide θ (g θ) ∧ ∀ r ∈ widths, |Fan.radialSize θ (g θ) r - r| ≤ 1/1000

def sectionAt (X : Region) (θ : ℝ) (r : ℝ) := X (θ,r)

def leaf (C β w l : ℝ) (g : Family) (X Y S : Region) :=
  All C β w l g X Y ∧
  ∀ θ ∈ belt, Original (sectionAt X θ) (sectionAt Y θ) (sectionAt S θ) ∧
    Fan.Ends C θ w l (g θ) (sectionAt S θ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Clip
end
