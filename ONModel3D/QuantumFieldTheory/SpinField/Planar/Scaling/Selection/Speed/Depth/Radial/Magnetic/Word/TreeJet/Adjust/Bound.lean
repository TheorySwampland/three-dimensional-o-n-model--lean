module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Adjust.Certificate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The adjusted report is supported in its original sensor and has a uniform one-leg norm. -/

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

variable {B : ℝ} (h : Certificate hν K P g N j book t R ρ T l hb x k r δ ζ ε C₀ D η B)
local notation "G" => value hν K P g N j book t R ρ T l

local notation "F₀" => fun a => Leaf.forecast K Y m₀ U s n x a k r C₀ δ
variable {u : Cut.Atom (Contact.form t)}

include h in
theorem Certificate.norm (hu : Allowed u) (hd : δ ≤ 1/2)
    (o : Entry.Output (A × Tag.Bits) (Z (point book t j u))) :
    testNorm k r (adjust (Q) K Y Z F₀ G k r δ u (point book t j u) o) ≤ 6*D := by
  obtain ⟨_,_,hf,_⟩ := h.physical u hu
  let a := point book t j u
  let z := adjust (Q) K Y Z F₀ G k r δ u a o
  let y := C (G u a o)
  have he := map_add_le_add (testNorm k r) (z-y) y
  rw [sub_add_cancel] at he
  have hh : testNorm k r y ≤ D := by
    rw [testNorm,radius_C,realNorm_eq]
    exact hf o
  refine he.trans ((add_le_add (h.small u hu o) hh).trans ?_)
  linarith only [h.cap,hd,mul_le_mul_of_nonneg_right hd (zero_le_one.trans h.cap)]

include h in
theorem Certificate.guard (hu : Allowed u) (hd : δ ≤ 1/2) :
    Guard k r (↑(Layout.field m N ρ j (point book t j u)) : Set Site)
      (output (Q) K Y Z F₀ G k r δ u (point book t j u)) (6*D) := by
  obtain ⟨hz,_⟩ := h.physical u hu
  rw [output_eq _ _ _ _ _ _ _ hz]
  have hl := Entry.presented h.context.interior (h.context.schedule.leg u hu)
  exact Located.guard (fun _ _ e => hl.bundle.reads e) _
    (by linarith only [h.cap]) (h.norm hu hd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Adjust
end
