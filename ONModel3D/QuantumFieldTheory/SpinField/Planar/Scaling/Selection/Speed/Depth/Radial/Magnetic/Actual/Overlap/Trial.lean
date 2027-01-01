module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Stream.Guess

/-! A joint polynomial trial with no prescribed central detector. -/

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

open Actual.Stream (pair terms fieldError rowError)
open Residual (Budget)

variable {A : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] {m : ℕ} {K : Channel (width m) A}
    {κ : ℝ} {q : Time → Letters A} {S S' : ℕ → ℕ}

def crop (h : ∀ s, S' s ≤ S s) (F : ∀ s : Time, Reverse.Row A (S s.1)) (s : Time) :=
  (F s).comp (Reverse.lift (A := A) (h s.1))

set_option maxHeartbeats 1500000 in
structure Trial (hc : Meet.Mixing.Interior K) (β : Group3 →* Equiv.Perm A)
    (hκ : 0 < κ) (l : Filter ℕ) (y : ℕ → ℝ)
    (hq : ∀ i, Lower (q i) κ) (hh : ∀ i, Homogeneous (q i))
    (S : ℕ → ℕ)
    (H : Time → Layers A) (F : ∀ s : Time, Reverse.Row A (S s.1))
    (T : ∀ s : Time, Update.Power.Pair A (S s.1)) (j : ℕ) : Prop where
  small : ∃ k ≥ (2:ℕ), ∀ B > (0:ℝ),
    Budget (I := Time) (A := A) (slice l y B) (fun s => y s.1) q (q ∘ after) (S := fun s => S s.1)
      (fun s => pair (S := S) H F s) 7 k
  high : ∃ k ≥ (2:ℕ), ∀ B > (0:ℝ),
    Budget (I := Time) (A := A) (slice l y B) (fun s => y s.1) (q ∘ after) q (S := fun s => S s.1)
      (fun s => terms hc hκ hq S j s (pair (S := S) H F s) - T s) (j-1) k
  converges : ∀ B > (0:ℝ), ∀ᶠ s in slice l y B,
    HasSum (fun r => (Hilbert.tests (q (after s))).expand (box r) ((T s).1 r))
      (summed (q (after s)) (T s).1)
  symmetric : ∀ B > (0:ℝ), ∀ᶠ s in slice l y B, Invariant β (H s)
  field : ∀ k : ℕ, 2 ≤ k → ∀ B > (0:ℝ), ∃ d > (0:ℝ),
    ∀ᶠ s in slice l y B, ∀ ht : K.push (q s) = q (after s),
      Source.Bound (q (after s)) k d (y s.1^j)
        (fieldError hh hκ hq H s ht - summed (q (after s)) (T s).1)
  row : ∀ B > (0:ℝ), ∀ᶠ s in slice l y B, rowError hc hκ hq (S := S) H F s = (T s).2

def Trial.Tight (hc : Meet.Mixing.Interior K)
    (hκ : 0 < κ) (l : Filter ℕ) (y : ℕ → ℝ)
    (hq : ∀ i, Lower (q i) κ)
    (S : ℕ → ℕ)
    (H : Time → Layers A) (F : ∀ s : Time, Reverse.Row A (S s.1))
    (T : ∀ s : Time, Update.Power.Pair A (S s.1)) (j : ℕ) : Prop :=
  ∃ k ≥ (2:ℕ), ∀ B > (0:ℝ),
    Budget (I := Time) (A := A) (slice l y B) (fun s => y s.1) (q ∘ after) q (S := fun s => S s.1)
      (fun s => terms hc hκ hq S j s (pair (S := S) H F s) - T s) j k


omit [Nonempty A] in
theorem Trial.Tight.lower {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {l : Filter ℕ} {y : ℕ → ℝ} {hq : ∀ i, Lower (q i) κ}
    {H : Time → Layers A} {F : ∀ s : Time, Reverse.Row A (S s.1)}
    {T : ∀ s : Time, Update.Power.Pair A (S s.1)} {j : ℕ}
    (h : Trial.Tight hc hκ l y hq S H F T j) (hy : PositiveScale l y) :
    ∃ k ≥ (2:ℕ), ∀ B > (0:ℝ),
    Budget (I := Time) (A := A) (slice l y B) (fun s => y s.1) (q ∘ after) q (S := fun s => S s.1)
      (fun s => terms hc hκ hq S j s (pair (S := S) H F s) - T s) (j-1) k := by
  obtain ⟨k,hk,h⟩ := h
  exact ⟨k,hk,fun B hB => (h B hB).lower (Residual.scale_slice hy B) (Nat.sub_le ..) le_rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap
end
