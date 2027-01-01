module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Crop.Power
import Mathlib.Tactic.Abel

/-! Write the complete row residual as a single sum including degree zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap

open Filter Reference Residual
open Meet (PositiveScale)
open Reverse (Row lift normAt normAt_nonneg normAt_mono)
open Actual.Update.Dual (Priced)
open scoped Classical

local notation "Time" => ℕ × ℤ

variable {A : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A]
    {l : Filter ℕ} {y : ℕ → ℝ} {q : Time → Letters A}
    {S : ℕ → ℕ} {F G : ∀ s : Time, Reverse.Row A (S s.1)}
open MeasureTheory NonGaussian
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Actual.Update (Layers)
open Actual.Update.Power (Pair update)
open Actual.Update.Ring (Physical Step input span)
open Actual.Update.Dual (reading)
open Meet.Reading (positive)
open Chain.Scale.Report.Gain.Carrier (Decays)

local notation "Ω" => SpinConfiguration 2
variable {m S₀ n : ℕ} {K : Channel (width m) A}
    {ν : ProbabilityMeasure Ω} {η : ℝ} {hc : Meet.Mixing.Interior K} {κ : ℝ}
    {hq : ∀ i, Lower (q i) κ} {hκ : 0 < κ} {H : Time → Layers A} {S' : ℕ → ℕ}
open Actual.Stream (pair rowError terms orders)
open Finset

def difference (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ i, Lower (q i) κ)
    (S : ℕ → ℕ) (H : Time → Layers A) (F : ∀ i : Time, Reverse.Row A (S i.1))
    (j : ℕ) (i : Time) :=
  (terms hc hκ hq S j i (pair (S := S) H F i)).2 - rowError hc hκ hq H F i (S := S)

variable (hc hκ hq S H F)

set_option maxHeartbeats 1200000 in
theorem first (i : Time) (ht : K.push (q i) = q (after i)) :
    rowError hc hκ hq H F i (S := S) = F i - piece hc hκ hq S H F 0 i := by
  apply LinearMap.ext
  intro f
  rw [piece,Update.Power.update,LinearMap.sub_apply,LinearMap.add_apply,
    Update.Dual.reading_apply,Update.Dual.reading_apply,
    Update.response_first hc (positive (hq i) hκ) (positive (hq (after i)) hκ) ht,
    Update.posterior_zero]
  rw [← sub_sub]
  rfl

set_option maxHeartbeats 1200000 in
theorem expanded (j : ℕ) (i : Time) (ht : K.push (q i) = q (after i)) :
    difference hc hκ hq S H F j i =
      (∑ d ∈ range (orders j+1), piece hc hκ hq S H F d i) - F i := by
  rw [difference,first (hc := hc) (hκ := hκ) (hq := hq) (S := S) (H := H) (F := F) i ht,Finset.sum_range_succ']
  simp only [terms,Polynomial.pieces,Prod.snd_sum,Polynomial.nonlinear,piece]
  abel

theorem piece_unit (i : Time) (d : ℕ) :
    piece hc hκ hq S H F d i 1 = if d = 0 then F (after i) 1 else 0 := by
  cases d with
  | zero =>
    rw [piece,Update.Power.update,LinearMap.add_apply,Update.Dual.reading_one,
      add_zero,Update.Dual.reading_apply,Update.posterior_zero]
    change F (after i) (Reverse.predict hc hκ (fun _ => hq i) (S i.1) 0 1) = _
    rw [Reverse.predict_one]
    rfl
  | succ d =>
    rw [piece,Update.Power.update_zero,ite_eq_right (Nat.succ_ne_zero _)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap
end
