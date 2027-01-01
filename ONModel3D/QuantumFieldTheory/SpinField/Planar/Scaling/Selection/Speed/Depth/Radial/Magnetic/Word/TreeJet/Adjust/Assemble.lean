module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Adjust.Occurrence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Calibrate one predictor for every atom, and compare all ordinary products on the common cylinder. -/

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

theorem Witness.estimate {u : Cut.Atom (Contact.form t)} (hu : Allowed u) :
    ∃ ξ, Accurate R T ξ l (scene t) u ∧ ξ * unit l (scene t) u ≤ (Signal.step F j).val := by
  have hw := h.singleton _ hu
  obtain ⟨ξ,hξ,hs,ht⟩ := h.accuracy _ hw
  have hm : u ∈ ({u} : Words t) := Multiset.mem_singleton.mpr rfl
  refine ⟨ξ,ht u hm,?_⟩
  rw [← congrArg (fun a => unit a (scene t) u) h.ratio]
  exact (mul_le_mul_of_nonneg_left (hw.units _ hm).2 hξ).trans hs

theorem Witness.visible {u : Cut.Atom (Contact.form t)} (hu : Allowed u) :
    Visible hν K P g N j book t R ρ T l D η u (point book t j u) := by
  have hw := h.singleton _ hu
  obtain ⟨i,hi⟩ := exists_index book t j u
  have hg : 32 ≤ (g:ℝ) * ρ.val := le_trans (by norm_num) h.room
  have hy := Entry.original h.context.interior h.context.schedule hw hg (h.parcel _ hw) i
  have hz := (h.context.schedule.indexed hw i).within h.context.interior
  have hv := (h.occurrence hw i hy.within hz).1
  rw [Layout.located hw,hi] at hv
  exact hv

open Layout (budget)
variable [Nonempty A] {B : ℕ} {b : ℝ}

set_option maxHeartbeats 2600000 in
theorem Witness.assemble
    (ho : ∀ w : Words t, Ready ε t j w →
      ∀ hy : ∀ i : Index (marks book t j w), Entry.support K (Y ((marks book t j w).get i)) ⊆ S,
      Leaf.Observed K Y m₀ x (marks book t j w) hb hy k r C₀ δ c b j)
    (h₀ : 1 ≤ C₀) (hC : C₀ ≤ D) (hd : 0 ≤ δ) (hu : δ ≤ 1/2)
    (hb' : 1 ≤ b) (hη : exp (-c*j) * b ≤ η)
    (hB : budget m N ≤ B) (hm : Transferable K B j k r δ η (Q))
    (hs : StableLaw K B j k r δ η (Q)) :
    Certificate hν K P g N j book t R ρ T l hb x k r δ ζ ε C₀ D η (cost k b D) := by
  refine ⟨h.context,h₀.trans hC,h₀,hC,h.repeated,h.law,h.spacing_eq,h.ratio,h.fits,
    fun _ hu => h.estimate hu,fun _ hu => h.visible hu,?_,?_⟩
  · intro u _ a v f o
    refine (single K Y Z m₀ x v hb a u h₀ hd hu o).trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith only [hC]) hd
  intro w hw
  have hg : 32 ≤ (g:ℝ) * ρ.val := le_trans (by norm_num) h.room
  have hp := h.parcel _ hw
  have hv (i : Index (marks book t j w)) := h.occurrence hw i
    (Entry.original h.context.interior h.context.schedule hw hg hp i).within
    ((h.context.schedule.indexed hw i).within h.context.interior)
  exact ready m₀ x hb h.context hw hg hp G (ho w hw _) (zero_le_one.trans h₀)
    (h₀.trans hC) hC hd hu hb' hη (fun i => (hv i).2.1) (fun i => (hv i).2.2) hB hm hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Adjust
end
