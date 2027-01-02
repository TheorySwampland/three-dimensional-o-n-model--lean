module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Charge.Receipt
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Charge.Output
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Charge.Orbit
import Mathlib.Tactic.Ring

/-! Restore the entire right column from its measured scalar shells. The inverse multiplies on the right, so its first coefficient index is summed against the output of each inner template. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Charge

open Filter Network Critical WordJet
open Network.Flow (Frame Wide Tuning Sphere Hulled)
open Network.Flow.Mark (Space Book)
open Selection.Path.Series (Family)
open Meet.Resolvent (Sequence)
open Meet (window depth PositiveScale)
open QFTInfra.Foundation (Point radius)
open PowerSeries (coeff)
open scoped Classical Topology

variable {κ X A : Type} [Fintype κ] [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Frame κ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {q : Family ℕ X (Table.Map F.Tone)}
    {l : Filter ℕ} {w : ℕ → ℝ} {o : F.Tables} {α : Wide} {b : Book κ} {N : Tuning κ}
    {mark : Fin 2 → A → ℝ} {U : ℤ → Reference.Expansion ℕ A X}
    {V : ℕ → ∀ j : ℕ, X → X → (↥(box (j^2)) → A) → Direction}

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2048


open Finset
open Reconcile.Dynamic (dual)
open Flow.Joint.Density (bridgeMatrix)
open scoped Matrix

variable [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    (N : Tuning κ)
    (mark : Fin 2 → A → ℝ) (U : ℤ → Reference.Expansion ℕ A X)
    (V : ℕ → ∀ j : ℕ, X → X → (↥(box (j^2)) → A) → Direction)
    (L : Space Direction →ₗ[Direction] Direction) (s J : ℕ) (x y : X)
    (z : Point 2) (t : ℤ) (T i : ℕ)
    {η γ : ℝ} (f : Flow.Family → Direction)
    (hf : Flow.Fit F) (hp : Flow.Slot.Placement F (1/3)) (he : F.ends = b.ends)

local notation "g₀" => (z,F.tone t)
local notation "Y₀" => Measured.Input.sphere F N mark U V s J x y
local notation "R₀" => receipt F N mark U V b L s J x y g₀ T

include hf hp he
theorem row_value (hγ : 0 < γ) (Z : ℕ → Table.Map (κ × κ))
    (hZ : ∀ m ≤ i, ∀ d e, Z m (d,e) = weight (η/γ) t *
      coeff m (Word.Arm.inverse (bridgeMatrix F f 0) d e)) :
    (∑ m ∈ range (i+1), active F (Z m) (weight γ t • (R₀) (i-m))) +
       weight (η/γ) t • inactive F (weight γ t • (R₀) i) =
      weight η t • Recovery.right F b L Y₀ z f T i t := by
  have hg : ∃ k : ℤ, (g₀).2.val = F.period^k := ⟨t,rfl⟩
  funext d
  cases d with
  | inl d =>
    simp only [Finset.sum_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      map_smul,active_apply,inactive_apply,Sum.elim_inl,Pi.zero_apply,mul_zero,add_zero]
    change (∑ m ∈ range (i+1), weight γ t *
      ∑ l, Z m (l,d) * ∑ e, F.ends.right l e * (R₀) (i-m) (some e)) =
      weight η t * coeff i (((Measured.tail F b L (dual b L) Y₀ g₀ T) ᵥ*
        Word.Arm.inverse (bridgeMatrix F f 0)) d)
    rw [Matrix.vecMul,dotProduct,map_sum,mul_sum]
    conv_lhs =>
      arg 2
      intro m
      rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    rw [mul_comm (Measured.tail F b L (dual b L) Y₀ g₀ T l),PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,mul_sum]
    refine sum_congr rfl fun m hm => ?_
    rw [hZ m (mem_range_succ_iff.mp hm),
      tail_receipt N mark U V L s J x y T (i-m) hf hp he hg l,
      ← split_weight hγ η t]
    ring
  | inr d =>
    simp only [Finset.sum_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_smul,
      active_apply,inactive_apply,Sum.elim_inr,Pi.zero_apply,mul_zero,sum_const_zero,zero_add]
    change weight (η/γ) t * (weight γ t * -((R₀) i none)) =
      weight η t * coeff i (-Measured.bare F b L (dual b L) Y₀ g₀ T)
    rw [map_neg,bare_receipt N mark U V L s J x y T i hf hg,← mul_assoc,split_weight hγ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Charge
end
