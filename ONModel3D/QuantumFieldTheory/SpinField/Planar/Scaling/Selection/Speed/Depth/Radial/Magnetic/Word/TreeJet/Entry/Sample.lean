module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Entry.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Experiment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sample a single ring from a fixed bottom cylinder. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Finset WordJet PowerSeries
open scoped Classical

namespace Entry

open Critical Reference
open Meet.Erase (inputs rows)
open Meet.Reading (project)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {A I J ι : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype ι] [DecidableEq ι]
    {m n b c j : ℕ} {K : Channel (width m) A} {S : Finset Site} {D E : Set Site}
    {P : Kernel (↥S → A) I} {Q : Kernel (↥S → A) J}

abbrev Ring := ℕ × Finset Site

def support (K : Channel (width m) A) (r : Ring) := inputs K r.2 r.1

abbrev Output (A : Type) (r : Ring) := ↥r.2 → A

def sample (K : Channel (width m) A) (r : Ring) (h : support K r ⊆ S) :
    Kernel (↥S → A) (Output A r) where
  prob x y := (rows K r.2 r.1 (project h x)).mass y
  nonneg _ _ := (UniqueCFT.Report.Law.positive _ _).le
  total _ := UniqueCFT.Report.Law.total _

end Entry

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
