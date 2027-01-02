module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Handoff.Window
import Mathlib.Tactic.Positivity

/-! Take the inverse at the displaced physical center. The precision of the formal comparison is set by the signed time interval alone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Handoff

open Finset Filter Network WordJet Meet Selection.Path Selection.Path.Series
open Network.Flow (Frame Wide Tuning Hulled Sphere)
open Meet.Graph (Entries)
open Current.Price
open Real (exp log)
open scoped Classical Matrix Topology
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
set_option maxRecDepth 5100

variable {k : ℕ} {A B H Z : ℝ}
open Meet.Resolvent (Sequence)
open QFTInfra.Foundation (Point radius)
variable {κ X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {F : Frame κ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ℕ} {w J : ℕ → ℝ}
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {p : Family ℕ X (Table.Map F.Tone)} {C : ℝ} {o : F.Tables} {α : Wide}

open Flow.Mark (Book Space)
open Reconcile.Dynamic (dual pairing)
open Reconcile.Endpoint (length)
variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {ι : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {N : Tuning κ} {r : ℕ} {V : Flow.Family → ℝ} (s : F.Solvable ι N r o V)
    {b : Book κ} {L L' : Space Direction →ₗ[Direction] Direction}
    {t₀ : F.Tone} {t j n M P Q m : ℕ} {x : X} {z y ξ : Point 2}
    {ν δ ε d D : ℝ} {a v : ℤ} {O : Multiset Flow.Mark.Leg → Prop}

open Flow.Joint.Density (bridgeMatrix)
variable {M' : ℕ}
variable {K : ℝ} {u : Flow.Family} {i : ι} {t₁ : F.Tone}

theorem displaced (he : F.ends = b.ends) (hf : Flow.Fit F) (hC : Control.Covers F C)
    (h₀ : Allowance s w M k α R p t n x A H Z M') (ht : 0 ≤ w t) (hn : k ≤ n)
    (h : Measure.Applied w b L o α R p t x k M' t₀ ε j y d B P)
    (hL : L 1 = 1) (hB : Current.Price.amount F C*(2*D) ≤ B) (hD : A ≤ D)
    (hq : 2 * length F ≤ P)
    (hA : 2 ≤ A) (ha : |(a:ℝ)| ≤ A) (hv : |(v:ℝ)| ≤ A) (hm : (m:ℝ) ≤ A)
    (hz : radius (z-Limb.origin t₀) ≤ exp D) (hξ : radius (F.period^a • ξ) ≤ exp A) :
    ∀ i c, Comparison k Z H
      (dual b L (z + F.period^a • ξ,F.tone (a + Time.index F.long v m)) i c)
      (Arm.inverse (bridgeMatrix F (Read.word o α R p t n x (a + Time.index F.long v m)) 0) i c) := by
  have h₁ := one_le_two.trans hA
  have h₂ := (zero_le_one.trans h₁).trans hD
  have h₃ : D ≤ 2*D := le_mul_of_one_le_left h₂ one_le_two
  have h₄ : 2*D ≤ allowance F*(2*D) := le_mul_of_one_le_left (h₂.trans h₃) (allowance_one F)
  have hT : C * allowance F * (2*D) ≤ B :=
    (mul_le_mul_of_nonneg_right (le_max_right ..) (h₂.trans h₃)).trans hB
  have hclock := shifted F h₁ ha hv hm
  have hmeas := Cost.record h hq hL hf ht hn hC
    (show C * (allowance F * (2*D)) ≤ B by rwa [← mul_assoc]) (hA.trans (hD.trans (h₃.trans h₄)))
    (hclock.trans (mul_le_mul_of_nonneg_left (hD.trans h₃) (zero_le_one.trans (allowance_one F))))
    ((radius_bound (h₁.trans hD) hD hz hξ).trans (Real.exp_le_exp.mpr h₄))
    (show ((0:ℕ):ℝ) ≤ allowance F*(2*D) by rw [Nat.cast_zero]; exact h₂.trans (h₃.trans h₄))
  have hpair := Cost.Recorded.pair he hf hmeas (pow_nonneg ht _)
  exact h₀.inverse _ hclock _ hpair

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Handoff
end
