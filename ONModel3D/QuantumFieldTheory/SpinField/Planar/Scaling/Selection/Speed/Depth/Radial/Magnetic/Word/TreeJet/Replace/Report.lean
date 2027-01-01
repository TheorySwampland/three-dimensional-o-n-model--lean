module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Entry.Context
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Scalar.Reference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout.Box
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Original.Bundle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Short.Program

/-! The signed readings of the actual inner labels and inverted outer labels in the physical frame of their mark. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Replace

open Critical MeasureTheory NonGaussian
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Gap.Report (Test)
open StatisticalMechanics (move)
open Finset
open scoped Classical

local notation "Ω" => SpinConfiguration 2
variable {μ : ProbabilityMeasure Ω} {x : Site} {n r : ℕ}
    {H X Y : Observable} {C D K η : ℝ}

open Reference Network
open Network.Flow.Mark (Book)
open Network.Diagram (Chain)
open Layout (point sensor largeWall siteAt physical)
open Magnetic.Word.Geometry (Allowed scene Accurate Spaced)
open QFTInfra.Foundation (Point radius)
open Recovery.Letter (Sensor)
open Mesh.Root.Block (width)
variable {A κ : Type} [Fintype A] {m j N L B k : ℕ}
    {K₀ : Channel (width m) A} {F : Flow.Frame κ} {t : F.Tone} {b : Book κ}
    {R ρ : Spacing} {T ε ξ : ℝ} {i : Chain (Contact.form t)}
    {u : Cut.Atom (Contact.form t)} {hν : IsFreeBoundaryState betaChi μ}
local notation "R₀" => sensor m N ρ j
local notation "S₀" => box (Survey.extentBox m j)
local notation "n₀" => Cut.Lattice.wall R T B (scene t) i k


abbrev Report (A : Type) (m N : ℕ) (ρ : Spacing) (b : Book κ) (t : F.Tone) (j : ℕ) :=
  ∀ u : Cut.Atom (Contact.form t), Entry.Output A (sensor m N ρ j (point b t j u)) → ℝ

variable (h : Entry.Context K₀ N R ρ b t j ε)
    (hk : k < (Contact.form t).2.2 i+1)
    (P : Sensor A 0 L)

local notation "F₀" => Report A m N ρ b t j

def front (_h : Entry.Context K₀ N R ρ b t j ε) (_hk : k < (Contact.form t).2.2 i+1) (z : κ) (w : (b.inner z).support) (f : F₀)
    (y : ∀ a, Entry.Output A (Entry.template m N ρ b t j i k w.val.val w.val.val.point a)) :=
  ∏ a, f (Entry.atom t i k w.val.val w.val.val.point a) (y a)

def rear (_h : Entry.Context K₀ N R ρ b t j ε) (_hk : k < (Contact.form t).2.2 i+1) (z : κ) (w : (b.outer z).support) (f : F₀)
    (y : ∀ a, Entry.Output A (Entry.template m N ρ b t j i k w.val.val w.val.val.outer a)) :=
  ∏ a, f (Entry.atom t i k w.val.val w.val.val.outer a) (y a)

def inside (T : ℝ) (B : ℕ) (z : κ) (f : F₀) : Observable :=
  ∑ w : (b.inner z).support, b.inner z w.val •
    (h.front hk z w).read.shifted P (physical T B t i) (front h hk z w f)

def outside (T : ℝ) (B : ℕ) (z : κ) (f : F₀) : Observable :=
  ∑ w : (b.outer z).support, (b.outer z w.val * (w.val.val.scale b.base)⁻¹) •
    (h.rear hk z w).read.shifted P (physical T B t i) (rear h hk z w f)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Replace
end
