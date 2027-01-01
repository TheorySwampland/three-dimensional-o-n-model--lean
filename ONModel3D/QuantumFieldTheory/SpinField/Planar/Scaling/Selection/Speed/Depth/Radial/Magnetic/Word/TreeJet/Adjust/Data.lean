module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Adjust.Certificate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Replace.Data
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The adjusted physical predictions meet both wall tests used by the original lattice templates. -/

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

theorem Certificate.data (hs : 64*ρ.val ≤ ε) (he : 0 ≤ η) :
    Replace.Data h.context hν P T l (fun u => G u (point book t j u)) D η := by
  refine ⟨h.ratio,h.fits,hs,h.estimate,h.cap,he,?_⟩
  intro u hu q
  obtain ⟨ξ,hξ,hsmall⟩ := h.estimate u hu
  obtain ⟨_,hG,hf,h₁,h₂,_,_,hp⟩ := h.physical u hu
  exact Replace.from_axis (v := G u (point book t j u)) hu h.ratio h.mesh hξ hsmall h.context q hG hf h₁ h₂ hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Adjust
end
