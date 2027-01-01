module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Setting
import Mathlib.Tactic.Abel

/-! Write the reverse equation as one finite sum of paired readings,
including the linear terms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap

open Filter Finset Reference MeasureTheory
open Meet (PositiveScale window)
open Meet.Reading (positive Hilbert)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier (Decays advance)
open Chain.Scale.Report.Gain.Carrier.Tier (Symmetric Respects average Route)
open Chain.Scale.Report.Gain.Carrier.Spin.Drive (Adjacent ValidStep)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Chain.Scale.Report.Gain.Carrier.Relative (variation)
open Chain.Scale.Report.Gain.Carrier.Balance (Schedule)
open Update (Layers Invariant)
open Residual (slice after Rep)
open scoped Classical

local notation "Ω" => SpinConfiguration 2
local notation "Time" => ℕ × ℤ

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m : ℕ} {K : Channel (width m) A} {β : Group3 →* Equiv.Perm A} {r : Route A (Word A m)}
    {μ : Schedule} {ν : ProbabilityMeasure Ω} {hc : Meet.Mixing.Interior K}
    {κ δ η ε : ℝ} {hκ : 0 < κ} {l : Filter ℕ} {y : ℕ → ℝ} {S : ℕ → ℕ}
    {p q : Time → Letters A} {hp : ∀ i, Lower (p i) κ} {hq : ∀ i, Lower (q i) κ}
    {hh : ∀ i, Homogeneous (q i)} {V : Time → Layers A} {N : ℕ} {D : Detector A X}
    {hN : D.sites ⊆ box N} {hs : ∀ s, N ≤ S s}

open Residual (scale_slice on_slice time_limit absorb_nat)
open Reverse (Cost)

variable {H : Time → Layers A} {F : ∀ s : Time, Reverse.Row A (S s.1)}
    {T : ∀ s : Time, Update.Power.Pair A (S s.1)} {k j n : ℕ} {B : ℝ}

open Actual.Stream
open Chain.Scale.Report.Gain.Carrier.Couple (Shifts)
open Residual (subinterval next_slice)

variable {U : Time → Layers A} {G : ∀ s : Time, Reverse.Row A (S s.1)}
    {Z : ∀ s : Time, Update.Power.Pair A (S s.1)}
    {b c d e : ℝ} {u v a M J t : ℕ}
open Actual.Update (average)
open Actual.Update.Power (update)
open Actual.Update.Clip (order length)
open Actual.Update.Dual (Priced reading reading_apply)
open Actual.Update.Ring (input span)
open Chain.Scale.Report.Gain.Carrier.Spin.Sweep (absorb)
open Real (exp)
variable {i : ℕ}

omit [Nonempty A] in
theorem defect (hc : Meet.Mixing.Interior K) (hκ : 0 < κ)
    (hq : ∀ s, Lower (q s) κ) (V : Time → Layers A)
    (F : ∀ s : Time, Reverse.Row A (S s.1))
    (s : Time) (ht : K.push (q s) = q (after s)) (j : ℕ) :
    let p := positive (hq s) hκ
    let z := positive (hq (after s)) hκ
    rowError hc hκ hq (S := S) V F s -
        (terms hc hκ hq S j s (pair (S := S) V F s)).2 =
      F s - ∑ d ∈ range (orders j+1), (update hc p z (S s.1) d (pair (S := S) V F s)).2 := by
  intro p z
  have h₀ : reading (s := S s.1) hc p 0 (V s) (F (after s)) =
      (F (after s)).comp (Reverse.predict hc hκ (fun _ => hq s) (S s.1) 0) := by
    apply LinearMap.ext
    intro f
    erw [reading_apply,Update.posterior_zero]
    rfl
  have h₁ : reading (s := S s.1) hc p 1 (V s) (average z (S s.1)) =
      Polynomial.charge hc hκ (hq s) (S s.1) (V s) := by
    apply LinearMap.ext
    intro f
    rw [reading_apply,Update.response_first hc p z ht]
    rfl
  rw [terms,Polynomial.pieces,Prod.snd_sum,sum_range_succ' (n := orders j)]
  change F s - (F (after s)).comp (Reverse.predict hc hκ (fun _ => hq s) (S s.1) 0) -
    Polynomial.charge hc hκ (hq s) (S s.1) (V s) - (∑ i ∈ range (orders j), (update hc p z (S s.1) (i+1)
    (pair (S := S) V F s)).2) =
      F s - (_ + (reading (s := S s.1) hc p 0 (V s) (F (after s)) + reading (s := S s.1) hc p 1 (V s) (average z (S s.1))))
  rw [h₀,h₁]
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap
end
