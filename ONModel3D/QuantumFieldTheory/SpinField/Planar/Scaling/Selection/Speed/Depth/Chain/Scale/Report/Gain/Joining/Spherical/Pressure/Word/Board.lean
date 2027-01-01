module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Word.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Word.Slot

/-! The original alphabet and the alphabet of the new support labels have disjoint images in the same graph ring. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Word


open Reference Reference.Tuning Finset Translation.Vacuum
open Projection (Canvas)
open scoped Classical Topology

variable {X V : Type} [Fintype X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {G : Finset X → Type} [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℂ (G i)]
    {c : Canvas X} {ι : V →L[ℝ] ↥(c.space ℂ G)} {σ : V →L[ℝ] V}

variable {J : Type} {P : J → Type} [∀ j, NormedAddCommGroup (P j)]

abbrev Letter {I : Type} (G : I → Type) (P : J → Type) := (Σ i, G i) ⊕ (Σ j, P j)

structure Board (c : Canvas X) (ι : V →L[ℝ] ↥(c.space ℂ G)) (σ : V →L[ℝ] V)
    {J : Type} (P : J → Type) where
  H : Gas X
  count : ℕ
  positive : 0 < count
  joint : Multiset (Letter G P) → ℂ

namespace Board

variable (b : Board c ι σ P)

def layer : Layer V where
  X := X
  H := b.H
  S := c.live
  count := b.count
  positive := b.positive
  A := MvPolynomial (Letter G P) ℂ
  read := Word.read b.joint
  graph x i := MvPolynomial.X (Sum.inl ⟨i,c.atSet ℂ G i (ι x)⟩)
  sign := σ

def atom (_ : Board c ι σ P) (x : V) (i : Finset X) : Letter G P :=
  Sum.inl ⟨i,c.atSet ℂ G i (ι x)⟩

def encode (_ : Board c ι σ P) (v : ∀ j, P j) (j : J) : Letter G P := Sum.inr ⟨j,v j⟩

def recorded (b : Board c ι σ P) (j : J) (x : P j) : b.layer.A :=
  slot Function.Embedding.inr j x

end Board

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Word
end
