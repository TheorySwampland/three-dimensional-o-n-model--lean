module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Thick.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Adjust.Estimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Define the physical thick prediction for each atom and its accompanying lattice mark. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Adjust

open Filter Finset Real WordJet PowerSeries
open scoped Classical Topology

variable {k j d : ℕ} {r C₀ δ y H : ℝ} {v : Direction}

open Critical MeasureTheory NonGaussian StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Gap.Report (Test)
open Reference Recovery.Letter
open Recovery.Layer.Band (domain)
open Block (width center)
open Survey (span thickness Index)
open Meet.Mixing (mean)
open Chain.Scale.Report.Gain.Carrier (reader)
open Recovery.Layer.Band.Tree (iterate)
open Recovery.Letter.Restart (Repeated)
open Network
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (Allowed Ready Accurate scene unit site)
open Contact (Words marks)
open Target (atom)
open Layout (point siteAt)

local notation "Ω" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Ω} {g m L N l n₀ k₀ : ℕ}
    {κ : Type} {F : Flow.Frame κ} {book : Book κ} {t : F.Tone}
    {R ρ : Spacing} {T ε ξ ζ c D E η : ℝ} {w : Words t}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {K : Channel (width m) (A × Tag.Bits)} {P : Sensor (A × Tag.Bits) 0 L}
    {hν : IsFreeBoundaryState betaChi ν}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Expansion ℕ (A × Tag.Bits) X} {s : ℕ} {n : ℤ} {x : X}
    {hb : Baseline U s n}

local notation "S" => box (Survey.extentBox m j)
local notation "Y" => Entry.thin m g j
local notation "Z" => Layout.sensor m N ρ j
local notation "M" => marks book t j w
local notation "m₀" => fun i (x : A × Tag.Bits) => ζ * Tag.mark i x
local notation "Q" => table hb S x

def signal (hν : IsFreeBoundaryState betaChi ν) (m g j L : ℕ)
    (book : Book κ) (t : F.Tone) (R : Spacing) (T : ℝ) (l : ℕ)
    (u : Cut.Atom (Contact.form t)) (a : Signal.Mark) :=
  Thick.field hν m g j L a (Short.mesh R book.unit T l (scene t) u) (siteAt R T l t u)

def value (hν : IsFreeBoundaryState betaChi ν)
    (K : Channel (width m) (A × Tag.Bits)) (P : Sensor (A × Tag.Bits) 0 L)
    (g N j : ℕ) (book : Book κ) (t : F.Tone) (R ρ : Spacing) (T : ℝ) (l : ℕ)
    (u : Cut.Atom (Contact.form t)) (a : Signal.Mark) :
    Entry.Output (A × Tag.Bits) (Layout.sensor m N ρ j a) → ℝ :=
  if h : Entry.support K (Layout.sensor m N ρ j a) ⊆ box (Survey.extentBox m j) then
    Thick.forecast ν ((Entry.sample K (Layout.sensor m N ρ j a) h).obs P)
      (signal hν m g j L book t R T l u a)
  else 0

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem value_eq {a : Signal.Mark} (hz : Entry.support K (Z a) ⊆ S)
    (u : Cut.Atom (Contact.form t)) :
    value hν K P g N j book t R ρ T l u a = Thick.forecast ν
      ((Entry.sample K (Z a) hz).obs P) (signal hν m g j L book t R T l u a) :=
  dite_eq_left hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Adjust
end
