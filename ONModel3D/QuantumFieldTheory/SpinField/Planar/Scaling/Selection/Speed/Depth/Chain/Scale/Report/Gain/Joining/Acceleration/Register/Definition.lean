module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Count.Site
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Block.Geometry
public import Mathlib.Algebra.Order.Group.PiLex


/-! Deterministic registration of a finite family on an odd lattice.
Small supports are registered using the lexicographically first
site, independently of the other inputs and of their letters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register

open Finset
open Precision.Count (Connected)
open Stress.Fixed.Construction.Mesh.Root
open Block (width width_pos)
open scoped Classical


def anchor (X : Finset Site) : Site :=
  if h : X.Nonempty then (X.exists_min_image toLex h).choose else 0

def title (m : ℕ) (X : Finset Site) : Finset Site :=
  if X.card ≤ 54 then {Block.index 0 m (anchor X)} else X.image (Block.index 0 m)

def output (m : ℕ) (D : Finset (Finset Site)) := D.biUnion (title m)

def support (D : Finset (Finset Site)) := D.biUnion id

def size (D : Finset (Finset Site)) := ∑ X ∈ D, X.card

structure Packet (H : ℝ) (D : Finset (Finset Site)) : Prop where
  connected : ∀ X ∈ D, Connected H X
  apart : ∀ X ∈ D, ∀ Y ∈ D, X ≠ Y → ∀ x ∈ X, ∀ y ∈ Y, H < ‖x-y‖

def Cluster (m : ℕ) (H : ℝ) (D : Finset (Finset Site)) :=
  Packet H D ∧ Connected H (output m D)

def Alone (m : ℕ) (H : ℝ) (D : Finset (Finset Site)) (X : Finset Site) :=
  ∀ Y ∈ D, X ≠ Y → ∀ x ∈ X, ∀ y ∈ Y, H*width m/3 < ‖x-y‖

def Isolated (m : ℕ) (H : ℝ) (D : Finset (Finset Site)) (X : Finset Site) :=
  X.card = 1 ∧ Alone m H D X

structure Geometry (m : ℕ) (H r u δ : ℝ) : Prop where
  step : 0 < r
  radius : 0 ≤ u
  slack : 0 < δ
  thin : δ ≤ 1/10
  range : 6 ≤ H
  margin : 2*u ≤ r*H
  large : 54*H + u/r ≤ δ*width m

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register
end
