module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Isolate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Load

/-! A shell and two finite private randomizations on one cylinder of the initial layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey

open Critical Reference Finset Filter PowerSeries WordJet
open Meet.Erase (inputs rows)
open Meet.Reading (project)
open Stress.Fixed.Construction.Mesh.Root.Block (width center)
open Recovery.Layer.Band.Tree (combine extent)
open scoped Classical

variable {A X I J : Type} [Fintype A] [Fintype I] [Fintype J]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m t H : ℕ} {K : Channel (width m) A} {S : Finset Site} {u : Site}

def privateLaw (F : (↥S → A) → I → ℝ) :=
  (∀ y i, 0 ≤ F y i) ∧ ∀ y, ∑ i, F y i = 1

structure Sides (m t H : ℕ) (u : Site) (F : (↥S → A) → I → ℝ)
    (G : (↥S → A) → J → ℝ) : Prop where
  left : privateLaw F
  right : privateLaw G
  inside : ∀ y z, (∀ i : ↥S, i.val - center 0 (extent m t) u ∈
    box (combine (H/2) (extent m t)) → y i = z i) → F y = F z
  outside : ∀ y z, (∀ i : ↥S, i.val - center 0 (extent m t) u ∉
    box (combine H (extent m t)) → y i = z i) → G y = G z

def circle (K : Channel (width m) A) (a : inputs K (ring u H) t ⊆ S)
    (o : ↥(ring u H) → A) (y : ↥S → A) :=
  (rows K (ring u H) t (project a y)).mass o

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
