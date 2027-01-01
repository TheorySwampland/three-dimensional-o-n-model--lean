module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Crop.Defect
import Mathlib.Tactic.Abel

/-! A complete row defect has small cropping error and the error kills constants. -/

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

def err (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ i, Lower (q i) κ)
    (hs : ∀ i, S' i ≤ S i) (H : Time → Layers A)
    (F : ∀ i : Time, Reverse.Row A (S i.1)) (j : ℕ) (i : Time) :=
  (difference hc hκ hq S H F j i).comp (lift (hs i.1)) -
    difference hc hκ hq S' H (crop hs F) j i

set_option maxHeartbeats 1500000 in
theorem err_eq (hκ : 0 < κ) (hq : ∀ i, Lower (q i) κ) (hs : ∀ i, S' i ≤ S i)
    (H : Time → Layers A) (F : ∀ i : Time, Reverse.Row A (S i.1)) (j : ℕ)
    (i : Time) (ht : K.push (q i) = q (after i)) :
    err hc hκ hq hs H F j i =
      ∑ d ∈ range (orders j+1), ((piece hc hκ hq S H F d i).comp (lift (hs i.1)) -
        piece hc hκ hq S' H (crop hs F) d i) := by
  rw [err,expanded (hc := hc) (hκ := hκ) (hq := hq) (S := S) (H := H) (F := F) j i ht,
    expanded (hc := hc) (hκ := hκ) (hq := hq) (S := S') (H := H) (F := crop hs F) j i ht]
  apply LinearMap.ext
  intro f
  simp only [LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.sum_apply,crop,sum_sub_distrib]
  abel

theorem err_unit (hκ : 0 < κ) (hq : ∀ i, Lower (q i) κ) (hs : ∀ i, S' i ≤ S i)
    (H : Time → Layers A) (F : ∀ i : Time, Reverse.Row A (S i.1)) (j : ℕ)
    (i : Time) (ht : K.push (q i) = q (after i)) :
    err hc hκ hq hs H F j i 1 = 0 := by
  rw [err_eq hκ hq hs H F j i ht,LinearMap.sum_apply]
  apply Finset.sum_eq_zero
  intro d _
  rw [LinearMap.sub_apply,LinearMap.comp_apply,show lift (A := A) (hs i.1) 1 = 1 from rfl,
    piece_unit,piece_unit,show crop hs F (after i) 1 = F (after i) 1 from rfl,sub_self]

set_option maxHeartbeats 1800000 in
theorem err_flat [Nonempty A] (hκ : 0 < κ) (hq : ∀ i, Lower (q i) κ) (j : ℕ)
    (hf : ∃ k ≥ (2:ℕ), ∀ B > (0:ℝ),
      Budget (I := Time) (A := A) (slice l y B) (fun i => y i.1) q (q ∘ after)
        (S := fun i => S i.1) (fun i => Stream.pair (S := S) H F i) 7 k)
    (hy : PositiveScale l y) (hp : Physical ν η)
    (ht : ∀ B > (0:ℝ), ∀ᶠ i in slice l y B, Step ν hc (q i) (q (after i)) η)
    (hs : ∀ i, S' i ≤ S i) (hg : Wide l y S') :
    Flat l y q S' (err hc hκ hq hs H F j) := by
  have hw := Flat.sum (fun d => piece_flat (F := F) (S := S) hκ hq d hf hy hp ht hs hg)
    hy (orders j+1)
  apply hw.congr
  intro B hB
  exact (ht B hB).mono fun i hi => (err_eq hκ hq hs H F j i hi.push).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap
end
