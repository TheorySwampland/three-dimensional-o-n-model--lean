module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Blend
import Mathlib.Tactic.Positivity

/-! Move the first column forward by one time on the same overlap, keeping the unquotiented evolution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent

open Selection.Speed.Depth.Radial.Magnetic.Actual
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
open scoped Classical RealInnerProductSpace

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


open Actual.Polynomial (Converges)
open Exact (Local Normal Paired Evolves term total)
open Actual.Stream (fieldError)
open Actual.Overlap (Setting)
open Chain.Scale.Report.Gain.Carrier.Tier (zeroMean_decays)
open Actual.Update.Ring (input)
variable {I : Type} [Fintype I] {Z : I → Time → Layers A} {a : I → ℕ → ℝ}

open Actual.Residual (next_slice)

variable {hh' : ∀ i, Homogeneous (p i)} (hy : PositiveScale l y) (he : q ∘ after = p)

include hy he

omit [Nonempty A] in
theorem local_shift (h : Local l y q n V) : Local l y p n (V ∘ after) := by
  subst p
  intro k hk B hB
  obtain ⟨d,hd,ht⟩ := h k hk (B+1) (by positivity)
  exact ⟨d,hd,(next_slice hy B).eventually ht⟩

omit [Nonempty A] in
theorem normal_shift (h : Normal β hκ l y hq V) :
    Normal β hκ l y hp (V ∘ after) := by
  subst p
  exact fun B hB => (next_slice hy B).eventually (h (B+1) (by positivity))

theorem evolution_shift (h : Evolves hc hκ l y hq hh N j H V) :
    Evolves hc hκ l y hp hh' N j (H ∘ after) (V ∘ after) := by
  subst p
  intro k hk B hB
  obtain ⟨d,hd,ht⟩ := h k hk (B+1) (by positivity)
  exact ⟨d,hd,(next_slice hy B).eventually ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent
end
