module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Subchart.Strip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Window.Trim

/-! Move the primitive restricted to a belt back to the larger
chart. All its tests and the signed edge of the two belt pieces
agree on the nose. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Subchart

open Set Metric
open Refined.Cell (tile algebra pack index Resolves Fine)
open Refined.Transverse (Circles)

variable {ι : Type} [DecidableEq ι] [Fintype ι] {D : ι → Set ℂ}
    {A V E T : Set ℂ} {r b u : ℝ} {j : Finset ι} {S : Finset (Finset ι)}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {x Ω : H}
    {f : Finset (Finset ι) → ℝ}

open Refined.Valuation (observed four edge)
open Refined.Parity (Represents Tested)
open Refined.Refinement (restrict)
open scoped ENNReal

local notation "D₀" => clip V D
local notation "X" => Finset (Finset ι)
local notation "I" => index A D
local notation "L" => tile V D₀
local notation "G" => tile A D

variable (h : Resolves A D V)
include h

theorem local_test (m : Parity.Bounded (algebra M A D) Ω)
    (t : Tested (algebra M V D₀) x Ω (Cell.apart L r) f)
    (hs : S ⊆ I V) :
    Restricted (algebra M A D) x Ω (Cell.apart G r) S f := by
  refine ⟨m,t.unit,?_⟩
  intro U B C ht
  have hp : Valuation.Cut (Cell.apart L r) (fun _ => True) U B C := by
    refine ⟨trivial,ht.left,ht.right,?_⟩
    intro i hi j hj
    have he := ht.apart i hi j hj
    refine ⟨he.1,fun z hz w hw => ?_⟩
    rw [cut h] at hz hw
    exact he.2 _ hz.2 _ hw.2
  have hh := t.reads hp
  have hu := ht.valid.trans hs
  obtain ⟨h₁,h₂⟩ := Finset.union_subset_iff.mp hu
  obtain ⟨h₃,h₄⟩ := Finset.union_subset_iff.mp h₁
  have h₅ := Finset.union_subset h₃ h₂
  simpa only [Represents,Parity.changeAt,observed,four,Parity.cost,
    cells h M hu,cells h M h₁,cells h M h₃,cells h M h₄,cells h M h₅] using hh

theorem signed {J B O : X} (_hj : J ⊆ B) (hb : B ⊆ O) (ho : O ⊆ I V)
    (a : ℝ) (f : X → ℝ) :
    four ((Cell.grid L a).energy f) ∅ (B \ J) (O \ B) =
      four ((Cell.grid G a).energy f) ∅ (B \ J) (O \ B) := by
  have hi := hb.trans ho
  have h₁ : B \ J ⊆ I V := Finset.sdiff_subset.trans hi
  have h₂ : O \ B ⊆ I V := Finset.sdiff_subset.trans ho
  have h₃ := Finset.union_subset h₁ h₂
  have he {S : X} (hs : S ⊆ I V) := energy a (fun _ hk => piece h hk) f hs
  rw [four,four,Finset.empty_union,Finset.empty_union,he h₁,he h₂,he h₃,
    he (Finset.empty_subset _)]

theorem trim {J B O : X} (hj : J ⊆ B) (hb : B ⊆ O) (ho : O ⊆ I V)
    (m : Parity.Bounded (algebra M A D) Ω) (t : Tested (algebra M V D₀) x Ω (Cell.apart L r) f)
    (hg : ∀ i j, (Cell.grid G b).separated i j → Cell.apart G r i j) :
    edge ((Cell.grid G b).energy (restrict (O \ J) f)) B =
      four ((Cell.grid L b).energy f) ∅ (B \ J) (O \ B) := by
  rw [(local_test h m t (Finset.sdiff_subset.trans ho)).edge_trim hg hj hb,
    signed h hj hb ho]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Subchart
end
