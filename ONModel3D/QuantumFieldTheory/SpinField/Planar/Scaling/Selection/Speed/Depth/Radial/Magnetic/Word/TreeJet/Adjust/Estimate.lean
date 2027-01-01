module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Local.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Entry.Sample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One calibrated forecast per atom and mark, independent of their position in the containing word. -/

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

variable {A ι : Type} [Fintype A] {S : Finset Site} {m : ℕ}
    (Q : Model (↥S → A)) (K : Channel (width m) A) (Y Z : Mark → Entry.Ring)
    (f : ∀ a, Output A (Y a) → Direction) (g : ι → ∀ a, Output A (Z a) → ℝ)
variable (u : ι) {a : Mark}

def adjust (k : ℕ) (r δ : ℝ) (u : ι) (a : Mark) : Output A (Z a) → Direction :=
  if h : Entry.support K (Z a) ⊆ S ∧ Entry.support K (Y a) ⊆ S then
    Q.correct (sample K (Z a) h.1) (sample K (Y a) h.2) k r δ (f a) (g u a)
  else fun o => C (g u a o)

def output (k : ℕ) (r δ : ℝ) (u : ι) (a : Mark) : (↥S → A) → Direction :=
  if h : Entry.support K (Z a) ⊆ S then
    report (sample K (Z a) h) (adjust Q K Y Z f g k r δ u a)
  else 0

theorem adjust_eq (hz : Entry.support K (Z a) ⊆ S) (hy : Entry.support K (Y a) ⊆ S) :
    adjust Q K Y Z f g k r δ u a =
      Q.correct (sample K (Z a) hz) (sample K (Y a) hy) k r δ (f a) (g u a) :=
  dite_eq_left ⟨hz,hy⟩

theorem output_eq (hz : Entry.support K (Z a) ⊆ S) :
    output Q K Y Z f g k r δ u a =
      report (sample K (Z a) hz) (adjust Q K Y Z f g k r δ u a) := dite_eq_left hz

theorem charge_pos [Nonempty A] (hz : Entry.support K (Z a) ⊆ S) (o : Output A (Z a)) :
    0 < Q.charge (sample K (Z a) hz) o :=
  sum_pos (fun i _ => mul_pos (Q.positive i) (UniqueCFT.Report.Law.positive _ o)) univ_nonempty

theorem small [Nonempty A] {B : ℝ} (hd : 0 ≤ δ) (hu : δ ≤ 1/2)
    (h₁ : ∀ i, testNorm k r (f a i - C (coeff 0 (f a i))) ≤ δ)
    (h₂ : ∀ i, testNorm k r (f a i) ≤ B) (hB : 0 ≤ B) (o : Output A (Z a)) :
    testNorm k r (adjust Q K Y Z f g k r δ u a o - C (g u a o)) ≤ δ*(4*B+1) := by
  unfold adjust
  split
  · rename_i h
    exact Q.correction _ _ o (charge_pos Q K Z h.1 o) hd hu _ _ h₁ h₂
  rw [sub_self,map_zero]
  positivity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Adjust
end
