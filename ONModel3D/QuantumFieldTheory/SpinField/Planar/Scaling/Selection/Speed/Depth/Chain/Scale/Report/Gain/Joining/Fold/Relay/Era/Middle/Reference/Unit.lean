module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Ratio.Definition
import Mathlib.Tactic.Ring

/-! Exact changes of magnetic unit telescope before taking jets, with no displacement of the two physical sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Reference

set_option maxHeartbeats 1200000
set_option maxRecDepth 4600
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1536

open Critical Filter Finset Meet Network Selection.Path Selection.Path.Series
open Selection.Reference (Expansion)
open Network.Flow (Frame Wide Tuning)
open Meet.Resolvent (Sequence)
open Density.Graph
open WordJet PowerSeries
open Real (exp log)
open scoped Classical Topology

variable {κ X A : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Frame κ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ℕ} {w J : ℕ → ℝ} {o : F.Tables} {u : Wide}
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {q : Family ℕ X (Table.Map F.Tone)}
    {v : Family ℕ X X} {d : ℕ → X}
    {m k M j s : ℕ} {B G : ℝ}

variable [Fintype A] {mark : Fin 2 → A → ℝ} {U : ℤ → Expansion ℕ A X}
    {a : ℤ} {x : X}

theorem distance_shift (F : Frame κ) (j : ℕ) (a : ℤ) (i m : ℕ) :
    Ratio.distance F j (a-i) m = Ratio.distance F j a (i+m) := by
  rw [Ratio.distance,Ratio.distance,
    show (j:ℤ)+(a-i) = ((j:ℤ)+a) + -(i:ℤ) by omega,
    zpow_add₀ F.period_pos.ne',zpow_neg,zpow_natCast]
  change ⌊_ * ((F.period^m)⁻¹ * F.ends.unit.val)⌋₊ =
    ⌊_ * ((F.period^(i+m))⁻¹ * F.ends.unit.val)⌋₊
  rw [pow_add,mul_inv,mul_assoc,mul_assoc]

theorem weight_shift (F : Frame κ) (mark : Fin 2 → A → ℝ) (U : ℤ → Expansion ℕ A X)
    (s j : ℕ) (x : X) (a : ℤ) (i m : ℕ) :
    Ratio.weight F mark U s j x (a-i) m = Ratio.weight F mark U s j x a (i+m) := by
  rw [Ratio.weight,Ratio.weight,distance_shift]

theorem physical_product {d : ℕ}
    (h : ∀ i ≤ d, constantCoeff (Ratio.weight F mark U s j x a i) ≠ 0) :
    ∏ i ∈ range d, Ratio.physical F mark U s j x (a-i) 1 =
      Ratio.physical F mark U s j x a d := by
  induction d with
  | zero => rw [prod_range_zero,Ratio.physical,PowerSeries.mul_inv_cancel _ (h _ le_rfl)]
  | succ d ih =>
    rw [prod_range_succ,ih (fun i hi => h i (Nat.le_succ_of_le hi))]
    unfold Ratio.physical
    rw [weight_shift F mark U s j x a d 0,weight_shift F mark U s j x a d 1,Nat.add_zero]
    rw [← mul_assoc,mul_assoc _ _ (Ratio.weight F mark U s j x a d),
      PowerSeries.inv_mul_cancel _ (h _ (Nat.le_succ d)),mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Reference
end
