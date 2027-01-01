module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Stream.Variation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Stream.Scaling
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Stream.Backward
import Mathlib.Tactic.Positivity

/-! Add the high tail of the substituted polynomial to the
Lipschitz estimate on the two actual one-step inputs. -/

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

open Update.Clip (order)

def out (j k k₁ : ℕ) := order (orders j+1) (max k₁ k)

def index (j k k₁ k₂ : ℕ) := max (reverseMoment j) (max (out j k k₁) k₂)

def diff (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ s, Lower (q s) κ)
    (S : ℕ → ℕ) (j : ℕ) (H U : Time → Layers A)
    (G : ∀ s : Time, Reverse.Row A (S s.1))
    (T : ∀ s : Time, Update.Power.Pair A (S s.1)) (s : Time) :=
  terms hc hκ hq S j s (full (S := S) H U G s) - T s

variable {U : Time → Layers A} {G : ∀ s : Time, Reverse.Row A (S s.1)}
    {M k₁ k₂ a : ℕ} {c : ℝ}

omit [Nonempty A] in
theorem merge (hy : PositiveScale l y) (hM : 1 ≤ M) (hj : n+3 ≤ j)
    (hb : Residual.Budget (I := Time) (A := A) (slice l y B) (fun s => y s.1) (q ∘ after) q (S := fun s => S s.1)
      (fun s => terms hc hκ hq S j s (pair (S := S) H F s) - T s) j k₂)
    (h : ∀ᶠ s in slice l y B,
      Update.Power.Bound (q (after s)) (q s) (2*M) (out j k k₁) a c (y s.1^(n+3))
        (terms hc hκ hq S j s (full (S := S) H U G s) -
          terms hc hκ hq S j s (pair (S := S) H F s))) (hc' : 0 < c) :
    ∃ d > (0:ℝ), ∃ b : ℕ, ∀ᶠ s in slice l y B,
      Update.Power.Bound (q (after s)) (q s) (2*M) (index j k k₁ k₂) b d
        (2*y s.1^(n+3)) (diff hc hκ hq S j H U G T s) := by
  obtain ⟨b,hb⟩ := hb
  obtain ⟨d,hd,hb⟩ := hb (2*M) (by omega)
  have h₁ : out j k k₁ ≤ index j k k₁ k₂ := (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : k₂ ≤ index j k k₁ k₂ := (le_max_right _ _).trans (le_max_right _ _)
  have hy' := scale_slice hy B
  refine ⟨min c d,lt_min hc' hd,max a b,?_⟩
  filter_upwards [h,hb,hy'.pos,hy'.zero.eventually_le_const one_pos] with s h hb hp hu
  have ht := (h.mono le_rfl h₁ (le_max_left a b) (min_le_left c d) le_rfl).add
    (hb.mono le_rfl h₂ (le_max_right a b) (min_le_right c d)
      (pow_le_pow_of_le_one hp.le hu hj)) (by omega)
  rw [sub_add_sub_cancel,← two_mul] at ht
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Stream
end
