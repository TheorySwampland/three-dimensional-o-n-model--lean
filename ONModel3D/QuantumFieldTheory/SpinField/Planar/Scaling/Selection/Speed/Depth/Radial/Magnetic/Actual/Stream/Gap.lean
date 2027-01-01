module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Stream.Guess
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Clip.Last

/-! Express the physical posterior residual through the same
local linear map as the polynomial equations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Stream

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

open Update (posterior_zero response_first)
open Update.Clip (gap length residual)
open Update.Dual (reading reading_apply)

theorem length_eq (j : ℕ) : orders j+1 = length j := by unfold orders length; omega


omit [Nonempty A] in
theorem gap_eq (hc : Meet.Mixing.Interior K) (hκ : 0 < κ)
    (hq : ∀ i, Lower (q i) κ) (H : Time → Layers A)
    (F : ∀ s : Time, Reverse.Row A (S s.1))
    (s : Time) (ht : K.push (q s) = q (after s)) (j : ℕ) :
    let a := positive (hq s) hκ
    let b := positive (hq (after s)) hκ
    rowError hc hκ hq (S := S) H F s -
        (terms hc hκ hq S j s (pair (S := S) H F s)).2 =
      gap hc a (length j) (H s) (Update.average a (S s.1)+F s)
        (Update.average b (S s.1)+(show Reverse.Row A (S s.1) from F (after s))) +
      reading (s := S s.1) hc a (length j) (H s) (F (after s)) := by
  intro a b
  have h₀ : reading (s := S s.1) hc a 0 (H s) (F (after s)) =
      (F (after s)).comp (Reverse.predict hc hκ (fun _ => hq s) (S s.1) 0) := by
    apply LinearMap.ext
    intro f
    erw [reading_apply,posterior_zero]
    rfl
  have h₁ : reading (s := S s.1) hc a 1 (H s) (Update.average b (S s.1)) = Polynomial.charge hc hκ (hq s) (S s.1) (H s) := by
    apply LinearMap.ext
    intro f
    rw [reading_apply,response_first hc a b ht]
    rfl
  have he := residual (s := S s.1) hc a b ht (orders j) (H s) (F s) (F (after s))
  rw [h₀,h₁,length_eq] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Stream
end
