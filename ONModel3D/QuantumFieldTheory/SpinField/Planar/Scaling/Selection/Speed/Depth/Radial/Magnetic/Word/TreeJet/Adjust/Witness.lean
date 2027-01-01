module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Adjust.Certificate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Adjust.Singleton
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The shared physical inputs at one depth, before applying any individual forecast bound. -/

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

structure Witness (hν : IsFreeBoundaryState betaChi ν)
    (K : Channel (width m) (A × Tag.Bits)) (P : Sensor (A × Tag.Bits) 0 L)
    (g N j : ℕ) (book : Book κ) (t : F.Tone) (R ρ : Spacing) (T : ℝ) (l : ℕ)
    {U : ℤ → Expansion ℕ (A × Tag.Bits) X} {s : ℕ} {n : ℤ} (hb : Baseline U s n)
    (x : X) (ζ ε D η : ℝ) : Prop where
  context : Entry.Context K N R ρ book t j ε
  consistent : Consistent U s n
  base : ∀ V, Profile.base ∘ Profile.test U s n («S» := V) = mean ((reader P).draw ν) V
  law : ∀ z, (table hb (box (Survey.extentBox m j)) x).base z =
    entries ((reader P).draw ν) (box (Survey.extentBox m j)) z
  spacing_eq : (spacing T).val * width L = (Signal.step F j).val
  ratio : F.ratio.val = (l:ℝ)
  fits : Tree.Fits R T F.protect l (scene t)
  repeated : Repeated L P.read
  aperture : ∃ e k' n₀, Thick.Aperture ν e k' n₀ j ∧ k' ≤ N ∧ Thick.Weak context.interior P j e
  tariff : ∃ E c, E ≤ D ∧ E * exp (-c*j) ≤ η ∧
    ∀ {w}, Contact.Parcel m g 0 j K w → Thick.Price hν K P g j w E c
  room : 128 ≤ (g:ℝ)*ρ.val
  scale : 0 < ζ
  parcel : ∀ w : Words t, Ready ε t j w → Contact.Parcel m g 0 j K (marks book t j w)
  singleton : ∀ u, Allowed u → Ready ε t j {u}
  accuracy : ∀ w : Words t, Ready ε t j w →
    ∃ ξ ≥ (0:ℝ), ξ * F.period ≤ (Signal.step F j).val ∧
      ∀ u ∈ w, Accurate R T ξ l (scene t) u

theorem Witness.mono {η' : ℝ} (h : Witness hν K P g N j book t R ρ T l hb x ζ ε D η)
    (he : η ≤ η') : Witness hν K P g N j book t R ρ T l hb x ζ ε D η' := by
  obtain ⟨E,c,hE,ht,hp⟩ := h.tariff
  exact ⟨h.context,h.consistent,h.base,h.law,h.spacing_eq,h.ratio,h.fits,h.repeated,h.aperture,
    ⟨E,c,hE,ht.trans he,hp⟩,h.room,h.scale,h.parcel,h.singleton,h.accuracy⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Adjust
end
