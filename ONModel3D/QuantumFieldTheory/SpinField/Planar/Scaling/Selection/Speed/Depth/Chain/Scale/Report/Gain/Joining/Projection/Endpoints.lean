module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Truncate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Admissible

/-! Data on one finite record joining two layers, possibly with many
steps in between. Its input radius may exceed its output radius.
Only the terminal observation is used to predict the input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection

open Filter Finset MeasureTheory Reference Carrier Carrier.Balance
open Meet.Reading (Hilbert project)
open Recovery.Letter (Word)
open Critical.Cut (box_subset)
open Real (exp)
open scoped Classical Topology

open Joining.Transport renaming reading → readAt
open Joining.Transport (reading_poster reading_diff expand_reading table_image)
open UniqueCFT.Report (Law)
open Meet.Taylor (table)
open Tier (Slim lo)

variable {A B : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {p : Letters A} {q : Letters B} {hp : ∀ S x, 0 < entries p S x}
    {hq : ∀ S y, 0 < entries q S y} {V : Hilbert p} {Y : Hilbert q}
    {m n N R k : ℕ} {d D c C M ε ρ : ℝ}

structure Prediction (hp : ∀ S x, 0 < entries p S x) (hq : ∀ S y, 0 < entries q S y)
    (V : Hilbert p) (Y : Hilbert q) (c C : ℝ) {X : Type} [Fintype X]
    (P : Law (Word X N)) (b : X → B) (u : Word X N → Word A R) (z : Site := 0) : Prop where
  width : N ≤ R
  input : Image P (table p hp (box R)) u
  output : Image P (table q hq (box N)) (terminal b)
  posterior : ∀ y, readAt hq N Y y =
    poster P (table q hq (box N)) (terminal b) (readAt hp R V ∘ u) y
  room : ∀ r : ℕ, r ≤ N → StatisticalMechanics.move z (box r) ⊆ box R
  localInput : ∀ r : ℕ, r ≤ N → ∀ x y : Word X N,
    (∀ i : ↥(box N), i.val ∈ box (2*r+2) → x i = y i) →
    ∀ i : ↥(box R), i.val ∈ StatisticalMechanics.move z (box r) → u x i = u y i
  guarded : ∀ {w n : ℕ} (hn : n ≤ N), 2*w+32 ≤ n →
    Balance.Shield P b w (box_subset hn) (C*exp (-(c*n)))

def Endpoints (hp : ∀ S x, 0 < entries p S x) (hq : ∀ S y, 0 < entries q S y)
    (V : Hilbert p) (Y : Hilbert q) (c C : ℝ) (z : Site := 0) : Prop :=
  ∀ N : ℕ, ∃ (X : Type) (_ : Fintype X) (R : ℕ) (P : Law (Word X N))
    (b : X → B) (u : Word X N → Word A R), Prediction hp hq V Y c C P b u z

variable {z : Site} {X : Type} [Fintype X] {P : Law (Word X N)} {b : X → B}
    {u : Word X N → Word A R}

theorem Prediction.read (h : Prediction hp hq V Y c C P b u z) (x : Word X N) :
    readAt hq N Y (terminal b x) = expect P (terminal b) (readAt hp R V ∘ u) x :=
  (h.posterior _).trans (h.output.expect _ x).symm

theorem Prediction.inner (h : Prediction hp hq V Y c C P b u z) (hn : n ≤ N) (x : Word X N) :
    readAt hq n Y (innerOutput b (box_subset hn) x) =
      expect P (innerOutput b (box_subset hn)) (readAt hp R V ∘ u) x := by
  rw [reading_poster hq hn]
  have ht := (table_image hq hn).expect (readAt hq N Y) (terminal b x)
  refine ht.symm.trans ?_
  rw [← h.output.fibre]
  have he : readAt hq N Y ∘ terminal b = expect P (terminal b) (readAt hp R V ∘ u) :=
    funext h.read
  rw [he]
  exact congrFun (tower P (sees_inner b (box_subset hn)) (readAt hp R V ∘ u)) x


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection
end
