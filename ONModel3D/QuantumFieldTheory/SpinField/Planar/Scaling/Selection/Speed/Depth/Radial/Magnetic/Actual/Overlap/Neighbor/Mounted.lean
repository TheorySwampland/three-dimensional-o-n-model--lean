module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Neighbor.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Neighbor.Prepare

/-! Build and crop a trial whose prescribed row is given before restriction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Neighbor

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

def Mounted [Nonempty A] (hc : Meet.Mixing.Interior K) (β : Group3 →* Equiv.Perm A)
    (hκ : 0 < κ) (l : Filter ℕ) (y : ℕ → ℝ)
    (hq : ∀ i, Lower (q i) κ) (hh : ∀ i, Homogeneous (q i))
    (S : ℕ → ℕ) (j : ℕ) (F : ∀ i : Time, Reverse.Row A (S i.1)) : Prop :=
  ∃ H T, Trial hc β hκ l y hq hh S H F T j

variable {δ : ℝ} {z : Time → Letters A} {hz : ∀ i, Lower (z i) κ}
    {hh' : ∀ i, Homogeneous (z i)}

set_option maxHeartbeats 1800000 in
theorem install [Nonempty A] (h : Trial hc β hκ l y hq hh S H F T j)
    (hu : Trial.Tight hc hκ l y hq S H F T j)
    (hS : Setting ν δ hc β l y z S') (he : q = z)
    (hp : Physical ν η) (hη : δ ≤ η) (hs : ∀ i, S' i ≤ S i) (hj : 0 < j) :
    Mounted hc β hκ l y hz hh' S' j (crop hs F) := by
  subst z
  exact ⟨_,_,Trial.crop h hu hS.positive hp (fun B hB =>
    (hS.step hη B hB).mono fun _ h => h.1) hs hS.panel hj⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Neighbor
end
