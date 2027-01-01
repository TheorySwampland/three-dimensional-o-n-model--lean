module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Adjust.Visible
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Adjust.Ready
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Information retained at one depth for every admissible atom and every ordinary word. -/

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

structure Certificate (hν : IsFreeBoundaryState betaChi ν)
    (K : Channel (width m) (A × Tag.Bits)) (P : Sensor (A × Tag.Bits) 0 L)
    (g N j : ℕ) (book : Book κ) (t : F.Tone) (R ρ : Spacing) (T : ℝ) (l : ℕ)
    {U : ℤ → Expansion ℕ (A × Tag.Bits) X} {s : ℕ} {n : ℤ} (hb : Baseline U s n)
    (x : X) (k : ℕ) (r δ ζ ε C₀ D η B : ℝ) : Prop where
  context : Entry.Context K N R ρ book t j ε
  cap : 1 ≤ D
  first : 1 ≤ C₀
  bound : C₀ ≤ D
  repeated : Repeated L P.read
  law : ∀ z, (table hb (box (Survey.extentBox m j)) x).base z =
    entries ((reader P).draw ν) (box (Survey.extentBox m j)) z
  mesh : (spacing T).val * width L = (Signal.step F j).val
  ratio : F.ratio.val = (l:ℝ)
  fits : Tree.Fits R T F.protect l (scene t)
  estimate : ∀ u, Allowed u → ∃ ξ, Accurate R T ξ l (scene t) u ∧
    ξ * unit l (scene t) u ≤ (Signal.step F j).val
  physical : ∀ u, Allowed u →
    Visible hν K P g N j book t R ρ T l D η u (point book t j u)
  small : ∀ (u : Cut.Atom (Contact.form t)), Allowed u →
    let a := point book t j u
    let v := value hν K P g N j book t R ρ T l
    let f := fun a => Leaf.forecast K (Entry.thin m g j) (fun i y => ζ * Tag.mark i y)
      U s n x a k r C₀ δ
    ∀ o, testNorm k r (adjust (table hb (box (Survey.extentBox m j)) x)
      K (Entry.thin m g j) (Layout.sensor m N ρ j) f v k r δ u a o - C (v u a o)) ≤ δ*(8*D+1)
  ordinary : ∀ w : Words t, Ready ε t j w →
    let W := Survey.panel K (Entry.thin m g j) (fun i y => ζ * Tag.mark i y) (marks book t j w)
    let v := value hν K P g N j book t R ρ T l
    let f := fun a => Leaf.forecast K (Entry.thin m g j) (fun i y => ζ * Tag.mark i y)
      U s n x a k r C₀ δ
    let Q' := table hb (box (Survey.extentBox m j)) x
    let a := fun u => output Q' K (Entry.thin m g j) (Layout.sensor m N ρ j) f v k r δ u
      (point book t j u)
    testNorm k r (W.series (Profile.test U s n) x - Q'.law ((w.map a).prod)) ≤ η * B^(w.card+1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Adjust
end
