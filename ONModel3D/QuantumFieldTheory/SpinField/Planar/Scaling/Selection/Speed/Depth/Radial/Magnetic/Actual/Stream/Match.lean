module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Stream.Guess
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Clip.Last
import Mathlib.Tactic.Positivity

/-! A comparison exponent pays the same moment for every row on
every logarithmic interval. The field moment remains arbitrary. -/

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

def Match (l : Filter ℕ) (y : ℕ → ℝ) (hh : ∀ s, Homogeneous (q s)) (S : ℕ → ℕ)
    (V H : Time → Layers A) (G F : ∀ s : Time, Reverse.Row A (S s.1))
    (n k : ℕ) : Prop :=
  2 ≤ k ∧ ∀ B > (0:ℝ),
    (∃ a : ℕ, ∀ᶠ s in slice l y B, Cost (q s) k a (y s.1^n) (G s - F s)) ∧
    ∀ J : ℕ, 2 ≤ J → ∃ d > (0:ℝ), ∃ b > (0:ℝ), ∃ u : ℕ, ∀ᶠ s in slice l y B,
      Rep (hh s) J d (y s.1^n) b (y s.1^(-(u:ℝ)))
        (summed (q s) (V s) - summed (q s) (H s))

def before (s : Time) := (s.1,s.2-1)

theorem before_slice (hy : PositiveScale l y) (B : ℝ) :
    Tendsto before (slice l y B) (slice l y (B+1)) := by
  refine tendsto_inf.mpr ⟨tendsto_comap_iff.mpr (time_limit l y B),tendsto_principal.mpr ?_⟩
  refine on_slice.mpr ?_
  filter_upwards [hy.large] with s hs i hi
  change ((i-1).natAbs:ℝ) ≤ (B+1)*window y s
  rw [add_mul,one_mul]
  refine le_trans ?_ (add_le_add hi hs)
  exact_mod_cast (show (i-1).natAbs ≤ i.natAbs + 1 by omega)

omit [Nonempty A] in
theorem subtract {p : Letters A} {U V : Reverse.Row A N} {a : ℕ} {D E : ℝ}
    (h : Cost p k a D U) (g : Cost p k a E V) : Cost p k a (D+E) (U-V) := by
  have hn : Cost p k a E (-V) := by
    rw [← neg_one_smul ℝ V]
    simpa only [abs_neg,abs_one,one_mul] using Update.Clip.scale_cost g (-1)
  rw [sub_eq_add_neg]
  exact h.add hn

omit [Nonempty A] in
set_option maxHeartbeats 1000000 in
theorem small_row (hy : PositiveScale l y)
    (h : ∀ B > (0:ℝ),
      Residual.Budget (I := Time) (A := A) (slice l y B) (fun s => y s.1) q (q ∘ after) (S := fun s => S s.1)
        (fun s => pair (S := S) H F s) 7 k) (hB : 0 < B) :
    ∃ a : ℕ, ∀ᶠ s in slice l y B, Cost (q s) k a (y s.1^7) (F s) := by
  obtain ⟨a,ha⟩ := (h (B+1) (by positivity)).row
  refine ⟨a,?_⟩
  filter_upwards [(before_slice hy B).eventually ha] with s hs
  change Cost (q (s.1,s.2-1+1)) k a (y s.1^7) (F (s.1,s.2-1+1)) at hs
  rw [sub_add_cancel] at hs
  exact hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Stream
end
