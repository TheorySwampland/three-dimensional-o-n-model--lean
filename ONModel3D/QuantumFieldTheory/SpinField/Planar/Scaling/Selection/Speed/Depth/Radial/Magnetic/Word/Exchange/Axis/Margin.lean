module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Axis.Mesh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Record

/-! The actual record gives the geometric margin required on both walls, uniformly in the physical lattice size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Axis

open Critical Filter Finset Real MeasureTheory NonGaussian WordJet PowerSeries
open TreeJet
open Stress.Fixed Stress.Fixed.Construction
open Mesh.Root.Block (width width_pos center)
open Recovery.Letter
open Recovery.Letter.Restart (Repeated)
open Recovery.Letter.Restart.Symmetry (Group3)
open Recovery.Layer.Band.Tree (combine width_combine one)
open Chain.Scale.Report.Gain.Carrier (reader)
open UniqueCFT.Report (Law)
open Survey (axis thickness span extentBox Index referenceMass)
open scoped Classical Topology

local notation "Ω" => SpinConfiguration 2
variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ν : ProbabilityMeasure Ω} {hν : IsFreeBoundaryState betaChi ν}
    {Z : Finset Site} {L m j g D E : ℕ}
    {P : Sensor (A × Tag.Bits) 0 L} {Q : Sensor (A × Tag.Bits) 0 (combine m L)}
    {K : Reference.Channel (width m) (A × Tag.Bits)}
    {F : TreeJet.Model (↥Z → A × Tag.Bits)} {w w' : List Signal.Mark}
    {p q : Reference.Letters (A × Tag.Bits)} {x : Site} {ζ c B H γ : ℝ}
    {ψ : RealTest} {e : Tag.Gain} {ξ τ : ℝ} {β : Group3 →* Equiv.Perm (A × Tag.Bits)}
    {u u' : Direction}

local notation "mark" => fun i (z : A × Tag.Bits) => ζ * Tag.mark i z
local notation "A₀" => A × Tag.Bits
local notation "V" => reader P
local notation "W" => reader Q

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem clearance (h : Expense.Record K g j w) (hg : 8 ≤ g) (hh : 4 ≤ thickness 4 j)
    (i : Index w) (L : ℕ) :
    4 ≤ (w.get i).2.1 ∧ 10*width L ≤ span m g (thickness 4 j) (w.get i) L ∧
    16*span m g (thickness 4 j) (w.get i) L ≤ (w.get i).2.1*width L := by
  obtain ⟨h₁,_,h₂,_⟩ := Magnet.span_size h.base hg hh h.parcel i L
  have he : 5 ≤ extentBox m j := by
    unfold extentBox
    exact (show 5 ≤ 1 + 11*width m by have := h.base; omega).trans
      (Nat.le_mul_of_pos_right _ (pow_pos (width_pos _) _))
  have hs : 5 ≤ Nat.sqrt (6*extentBox m j) := Nat.le_sqrt.mpr (by omega)
  have ht := (Nat.mul_le_mul_right (width L)
    (show 10 ≤ 2*Nat.sqrt (6*extentBox m j) by omega)).trans h₂
  exact ⟨Nat.le_of_mul_le_mul_right (by omega) (width_pos L),ht,h₁⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Axis
end
