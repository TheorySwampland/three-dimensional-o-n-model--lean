module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Model
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Eigen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Tail

/-! Low-energy calibration uses the conditional mean of a finite
table on the same letters as the posterior. An exterior table may
be any signed linear combination of its finitely many words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low

open Critical MeasureTheory Reference Meet.Reading
open Stress
open Stress.Insertion.Radial (Band)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Equator.Rigid (normalizedKernel normalizedLaw)
open Uniqueness.Rank.Radial.Wall.Read (space)
open scoped Classical RealInnerProductSpace

variable {A : Type} [Fintype A]

def value (W : Reader A) (T : Finset Site) (f : (↥T → A) → ℝ) (ω : Field 2) :=
  ∑ x, f x * probability W T x ω

theorem value_box (W : Reader A) (n : ℕ) (f : (↥(box n) → A) → ℝ) :
    value W (box n) f = mean W n f := rfl

abbrev band (Q : FieldLaw 2) (Δ : ℝ) := Band (magneticExtension (normalizedKernel Q)) Δ 3

def distant (R : Spacing) (T : Finset Site) : Prop :=
  (0 : Site) ∉ T ∧ ∀ i ∈ T, R.val+2 ≤ Critical.Interaction.radius (embed i)

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} (v : Model Q Δ m A)

structure Exterior (w : space Q Δ) where
  R : Spacing
  one : 1 ≤ R.val
  T : Finset Site
  remote : (0 : Site) ∉ T
  f : (↥T → A) → ℝ
  moment : MemLp (value v.W T f) 2 (normalizedLaw Q).toMeasure
  support : moment.toLp _ ∈ Radial.exterior v.system 0 R
  residual : Radial.outward v.system 0 R ⟨_,support⟩ - w ∈ (band Q Δ)ᗮ

def Outer : Prop := ∀ w ∈ band Q Δ, Nonempty (Exterior v w)

def Inner : Prop :=
  ∀ w ∈ band Q Δ, ∃ (n : ℕ) (f : (↥(box n) → A) → ℝ),
    (v.cylinder f).read v.system - w ∈ (band Q Δ)ᗮ

variable {v} {w : space Q Δ}

def Exterior.letter (e : Exterior v w) : Hilbert v.q := (Hilbert.tests v.q).expand e.T e.f

def Exterior.field (e : Exterior v w) : Radial.exterior v.system 0 e.R :=
  ⟨_,e.support⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low
end
