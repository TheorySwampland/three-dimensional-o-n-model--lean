module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Adjust.Witness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An indexed leg supplies the two physical wall errors and the weighted conditional comparison. -/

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

variable (h : Witness hν K P g N j book t R ρ T l hb x ζ ε D η)
local notation "G" => value hν K P g N j book t R ρ T l
local notation "F₀" => fun a => Leaf.forecast K Y m₀ U s n x a k r C₀ δ
local notation "v₀" => fun a => coeff 0 ∘ Leaf.raw K Y m₀ U s n x a
include h

set_option maxHeartbeats 2400000 in
theorem Witness.occurrence (hw : Ready ε t j w) (i : Index M)
    (hy : Entry.support K (Y (List.get M i)) ⊆ S)
    (hz : Entry.support K (Z (List.get M i)) ⊆ S) :
    let a := List.get M i
    let u := atom w i
    let V := Entry.sample K (Y a) hy
    let W := Entry.sample K (Z a) hz
    Visible hν K P g N j book t R ρ T l D η u a ∧
    (∀ z, |G u a z| ≤ D) ∧ (∑ o, (Q).charge W o *
      |(Q).average W V (v₀ a) o - G u a o|) ≤ η := by
  obtain ⟨e,k',n₀,ha,hk,he⟩ := h.aperture
  obtain ⟨E,c,hE,hη,hp⟩ := h.tariff
  obtain ⟨ξ,hξ,hs,ht⟩ := h.accuracy w hw
  have hx := Target.atom_mem i
  have hd := (mul_le_mul_of_nonneg_left (hw.units _ hx).2 hξ).trans hs
  rw [congrArg (fun a => unit a (scene t) (atom w i)) h.ratio] at hd
  have hv := Thick.axis h.context.interior h.repeated hb h.consistent h.base x h.law ha he
    (h.parcel w hw) (hp (h.parcel w hw)) hk h.room h.scale h.context.schedule hw
    h.ratio h.spacing_eq h.context.short i (ht _ hx) hd hy hz
  obtain ⟨hG,hg,hm,hu,hb',hD,hr,hP⟩ := hv
  dsimp only
  have hh (z) : |G (atom w i) (List.get M i) z| ≤ D := by
    rw [value_eq hz]
    exact (hg z).trans hE
  refine ⟨⟨hz,?_⟩,hh,?_⟩
  · dsimp only
    rw [value_eq hz]
    exact ⟨⟨hG.1,fun σ => (hG.2 σ).trans hE⟩,fun z => (hg z).trans hE,
      hu.trans hη,hb'.trans hη,hD,hr,hP⟩
  rw [value_eq hz]
  exact hm.trans hη

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Adjust
end
