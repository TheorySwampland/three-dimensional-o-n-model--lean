module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Adjust.Loss
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Adjust.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Link.Passage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use the measured thick predictions at every geometric occurrence, including template atoms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Adjust

open Filter Finset Real WordJet PowerSeries
open scoped Classical Topology

variable {k j d : ℕ} {r C₀ δ y H : ℝ} {v : Direction}

open Critical
open Reference (Channel)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Entry (Output sample)
open Signal (Mark)


open Network
open Network.Flow.Mark (Book)
open Contact (Words marks)
open Magnetic.Word.Geometry (Ready)
open Survey (Index)
open Layout (point sensor budget)
open Entry (thin)

variable {A X : Type} [Fintype A] [Nonempty A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m N g B : ℕ} {K : Channel (width m) A}
    {R ρ : Spacing} {κ : Type} {F : Flow.Frame κ} {book : Book κ} {t : F.Tone}
    {w : Words t} {ε η D b c : ℝ}
local notation "M₀" => marks book t j w
local notation "W" => box (Survey.extentBox m j)
local notation "Y" => thin m g j
local notation "Z" => sensor m N ρ j

open Reference (Expansion)
variable {E : ℤ → Expansion ℕ A X} {s : ℕ} {n : ℤ}
    (z : Fin 2 → A → ℝ) (x : X) (hb : Baseline E s n)
    (h : Entry.Context K N R ρ book t j ε) (hw : Ready ε t j w)
    (hg : 32 ≤ (g:ℝ) * ρ.val) (hp : Contact.Parcel m g 0 j K (marks book t j w))
    (G : Cut.Atom (Contact.form t) → ∀ a : Mark, Output A (sensor m N ρ j a) → ℝ)

local notation "Q" => table hb W x
local notation "Y₀" => fun i : Index M₀ => Entry.Single.within (Entry.original h.interior h.schedule hw hg hp i)
local notation "Z₀" => fun i : Index M₀ => Layout.Placed.within (h.schedule.indexed hw i) h.interior
local notation "f₀" => fun a => Leaf.forecast K Y z E s n x a k r C₀ δ
local notation "v₀" => fun a => coeff 0 ∘ Leaf.raw K Y z E s n x a
local notation "P" => fun i => sample K (Y (List.get M₀ i)) (Y₀ i)
local notation "T" => fun i => sample K (Z (List.get M₀ i)) (Z₀ i)
local notation "G₀" => fun i => G (Target.atom w i) (List.get M₀ i)

set_option maxHeartbeats 1800000 in
theorem ready
    (ho : Leaf.Observed K Y z x M₀ hb Y₀ k r C₀ δ c b j)
    (h₀ : 0 ≤ C₀) (hD : 1 ≤ D) (hC : C₀ ≤ D) (hd : 0 ≤ δ) (hu : δ ≤ 1/2)
    (hb' : 1 ≤ b) (hη : exp (-c*j) * b ≤ η) (hv : ∀ i o, |G₀ i o| ≤ D)
    (ht : ∀ i, ∑ o, (Q).charge (T i) o *
      |(Q).average (T i) (P i) (v₀ (List.get M₀ i)) o - G₀ i o| ≤ η)
    (hB : budget m N ≤ B) (hm : Transferable K B j k r δ η (Q))
    (hs : StableLaw K B j k r δ η (Q)) :
    testNorm k r ((Survey.panel K Y z M₀).series (Profile.test E s n) x -
      (Q).law ((w.map fun u => output (Q) K Y Z f₀ G k r δ u (point book t j u)).prod)) ≤
      η * cost k b D ^ (w.card+1) := by
  have hl (i : Index M₀) := Entry.thin_passage h.interior h.schedule hw hg hp i hB hm
  have hu₀ : 1 ≤ B := by unfold budget at hB; omega
  have hh := estimate K Y Z z x G hb (Target.atom (b := book) (j := j) w) Z₀ Y₀ ho h₀ hD hC hd hu hb' hη hv ht
    hl (hs (Nat.le_mul_of_pos_left _ hu₀) (Entry.ordinary_sensed h.interior h.schedule hw h.spread h.short hB h.large))
      (separate h hw)
  rw [product book j hw (output (Q) K Y Z f₀ G k r δ),Contact.marks_length] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Adjust
end
