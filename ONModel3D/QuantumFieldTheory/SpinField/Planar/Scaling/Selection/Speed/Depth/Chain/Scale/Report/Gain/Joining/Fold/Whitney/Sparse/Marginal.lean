module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Sparse.Signed

/-! Signed truncation commutes exactly with summing away a newly read finite row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Transfer

open Critical Reference Finset PowerSeries WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Magnetic.Word.Random (Kernel)
open Magnetic.Word.Latent (add triple outcome density stage Consistent outcome_nonneg average)
open Magnetic.Word.Probe (Reads)
open Magnetic.Word.Trace (Post Near Path Support advance)
open Magnetic.Word.Toll (evaluate)
open Magnetic.Word.Observation (scalar record Charge Budget)
open Meet.Reading (project)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J]
    {m B j n : ℕ} {K : Channel (width m) A} {S T : Finset Site} {i : ℤ}
    {F : Kernel (↥S → A) I} {G : Kernel (↥T → A) J}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X} {s s' k : ℕ} {x x' : X}
    {M ε η α δ H : ℝ} {d N : ℕ}
variable [MeasurableSpace A] {q q' : Letters A}
    {Y : Type} [Fintype Y] {D : Kernel (↥S → A) Y}
    {L : Kernel ((↥S → A) × Y) I} {R : Kernel ((↥S → A) × Y) J}

local notation "Q" => triple D L R
local notation "E" => add D L
local notation "P" => add D R

theorem identity (hu : Reads (entries q S) U s i) (hq : ∀ y, 0 < entries q S y)
    (F : Kernel (↥S → A) I) (x : X) (k : ℕ) :
    signed U s i x k F = mass (outcome q F) (scalar F U s i x k) := by
  funext a
  simp only [signed,mass,scalar,WordJet.read,mul_sum,Toll.weighted hu hq]

theorem as_mass (hu : Reads (entries q S) U s i) (hq : ∀ y, 0 < entries q S y)
    (hu' : Reads (entries q' S) U s' i) (hq' : ∀ y, 0 < entries q' S y)
    (F : Kernel (↥S → A) I) (x x' : X) (k : ℕ) :
    distance U s s' i x x' k F =
      gap (mass (outcome q F) (scalar F U s i x k))
        (mass (outcome q' F) (scalar F U s' i x' k)) := by
  unfold distance
  rw [identity hu hq F x k,identity hu' hq' F x' k]

theorem marginal (hu : Reads (entries q S) U s i) (hq : ∀ y, 0 < entries q S y)
    (D : Kernel (↥S → A) Y) (L : Kernel ((↥S → A) × Y) I)
    (x : X) (k : ℕ) (y : Y) :
    ∑ a, outcome q (add D L) (y,a) * scalar (add D L) U s i x k (y,a) =
      outcome q D y * scalar D U s i x k y := by
  simp only [scalar,WordJet.read,mul_sum,Toll.weighted hu hq,Toll.evaluate_eq]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  simp only [add,← sum_mul,← mul_sum,L.one,mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Transfer
end
