module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Adjust.Estimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Reassemble the indexed product of thick reports with the same scalar normalization at each reported atom. -/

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

open Survey (Index)
variable {Q K Y Z f g} {w : List Mark} (l : Index w → ι)
    (hz : ∀ i : Index w, Entry.support K (Z (w.get i)) ⊆ S)
    (hy : ∀ i : Index w, Entry.support K (Y (w.get i)) ⊆ S)
    {η B : ℝ} {U : Index w → Set Site}
local notation "T" => fun i => sample K (Z (w.get i)) (hz i)
local notation "R" => fun i => sample K (Y (w.get i)) (hy i)
local notation "f₁" => fun i => f (w.get i)
local notation "g₁" => fun i => g (l i) (w.get i)

theorem calibrate
    (v : ∀ i : Index w, Output A (Y (w.get i)) → ℝ)
    (h : SensorData Q T R k r δ B η f₁ v g₁)
    (hs : ∀ i, Passage Q k r δ η (U i) (T i) (R i))
    (ha : Q.Faithful (Kernel.independent T) k r δ η) (he : 0 ≤ η)
    (hd : 0 ≤ δ) (hu : δ ≤ 1/2) (hj : Pairwise fun i j => Disjoint (U i) (U j)) :
    testNorm k r (Q.law (∏ i, report (R i) (f₁ i)) -
      Q.law (∏ i, output Q K Y Z f g k r δ (l i) (w.get i))) ≤
      2*η*(3*(6*B))^(w.length+1) := by
  have hc := h.calibrate hs ha he hd hu hj
  rw [show Fintype.card (Index w) = w.length from Fintype.card_fin _] at hc
  have heq (i : Index w) : output Q K Y Z f g k r δ (l i) (w.get i) =
      report (T i) (Q.correct (T i) (R i) k r δ (f₁ i) (g₁ i)) := by
    rw [output_eq _ _ _ _ _ _ _ (hz i),adjust_eq _ _ _ _ _ _ _ (hz i) (hy i)]
  simp only [heq]
  exact hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Adjust
end
