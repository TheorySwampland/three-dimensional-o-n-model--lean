module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Current.Price.Allowance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Cost.Record

/-! The dual estimate is common to both ordinary and affine access. It uses only the independent zero-length Gram test and the physical reserve. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Price

open Finset Filter Network WordJet Meet Selection.Path Selection.Path.Series
open Network.Flow (Frame Wide Tuning Hulled Sphere)
open Meet.Graph (Entries)
open Exterior.Measured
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

def amount (F : Frame κ) (C : ℝ) := max (Limb.Match.reserve F) (C * allowance F)

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem amount_one (F : Frame κ) (C : ℝ) : 1 ≤ amount F C :=
  (Limb.Match.reserve_one F).trans (le_max_left ..)

theorem quotient (he : F.ends = b.ends) (hf : Flow.Fit F) (hC : Control.Covers F C)
    (h₀ : Allowance s w M k α R p t n x A H Z M') (ht : 0 ≤ w t) (hn : k ≤ n)
    (h : Measure.Applied w b L o α R p t x k M' t₀ ε j y d B P)
    (hL : L 1 = 1) (hB : amount F C*A ≤ B)
    (hq : 2 * length F ≤ P)
    (hA : 2 ≤ A) (ha : |(a:ℝ)| ≤ A) (hv : |(v:ℝ)| ≤ A) (hm : (m:ℝ) ≤ A)
    (hz : radius (z + F.period^a • ξ - Limb.origin t₀) ≤ exp A) :
    ∀ i c, Comparison k Z H
      (dual b L (z + F.period^a • ξ,F.tone (a + Time.index F.long v m)) i c)
      (Arm.inverse (bridgeMatrix F (Read.word o α R p t n x (a + Time.index F.long v m)) 0) i c) := by
  have h₁ := one_le_two.trans hA
  have h₂ := zero_le_one.trans h₁
  have hT : C * allowance F * A ≤ B :=
    (mul_le_mul_of_nonneg_right (le_max_right ..) h₂).trans hB
  let D := allowance F * A
  have hD : A ≤ D := le_mul_of_one_le_left h₂ (allowance_one F)
  have ht' : C * D ≤ B := by unfold D; rw [← mul_assoc]; exact hT
  have hclock := shifted F h₁ ha hv hm
  have hmeas := Cost.record h hq hL hf ht hn hC ht' (hA.trans hD) hclock
    (hz.trans (Real.exp_le_exp.mpr hD))
    (show ((0:ℕ):ℝ) ≤ D by simpa only [Nat.cast_zero] using h₂.trans hD)
  have hpair := Cost.Recorded.pair he hf hmeas (pow_nonneg ht _)
  exact h₀.inverse _ hclock _ hpair

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Price
end
