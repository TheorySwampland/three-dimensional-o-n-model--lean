module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Crop.Sum
import Mathlib.Tactic.Abel

/-! The restriction leaves the first component unchanged and modifies the second by the flat error. -/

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
open Recovery.Letter.Restart.Symmetry (Group3)

variable {β : Group3 →* Equiv.Perm A} {hh : ∀ i, Homogeneous (q i)}
    {j : ℕ} {T : ∀ i : Time, Pair A (S i.1)}

set_option maxHeartbeats 1600000 in
theorem match_row (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ i, Lower (q i) κ)
    (H : Time → Layers A) (F : ∀ i : Time, Reverse.Row A (S i.1))
    (T : ∀ i : Time, Pair A (S i.1)) (hs : ∀ i, S' i ≤ S i)
    (j : ℕ) (i : Time) (ht : K.push (q i) = q (after i))
    (hr : rowError hc hκ hq H F i (S := S) = (T i).2) :
    let V := terms hc hκ hq S j i (pair (S := S) H F i) - T i
    let W := terms hc hκ hq S' j i (pair (S := S') H (crop hs F) i) -
      ((T i).1,rowError hc hκ hq H (crop hs F) i (S := S'))
    let E := -err hc hκ hq hs H F j i
    W.1 = V.1 ∧ E 1 = 0 ∧ W.2 = V.2.comp (lift (hs i.1)) + E := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · simp only [Prod.fst_sub,terms,Polynomial.pieces,Prod.fst_sum,Polynomial.nonlinear,
      Update.Power.update,pair]
  · rw [LinearMap.neg_apply,err_unit hκ hq hs H F j i ht,neg_zero]
  · rw [Prod.snd_sub,Prod.snd_sub,← hr]
    change difference hc hκ hq S' H (crop hs F) j i =
      (difference hc hκ hq S H F j i).comp (lift (hs i.1)) + -err hc hκ hq hs H F j i
    rw [err]
    abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap
end
