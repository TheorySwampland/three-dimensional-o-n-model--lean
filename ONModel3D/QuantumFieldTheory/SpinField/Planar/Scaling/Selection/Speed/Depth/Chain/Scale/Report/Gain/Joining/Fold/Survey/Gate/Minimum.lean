module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Pattern

/-! The lower constant for a ring depends only on its maximum number of letters. The mesh and its center may be fixed after this constant is chosen. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Gate

open Finset Filter MeasureTheory ProbabilityTheory StatisticalMechanics
open Frontier (Bounded reading moment)
open Precision.Portion (Moment)
open Growth.Private (Volume)
open Reference Reflect.Readout
open scoped Classical Topology

variable {A U I : Type} [Fintype A] [Fintype U] {m : ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {v : Volume ν A U m} {n i : ℕ} {R : I → Set (QFTInfra.Foundation.Point 2)}
    {κ δ r : ℝ}

open Carrier
open Carrier.Contact (Words)
open Recovery.Letter (Word)
variable [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {T : I → Finset Site} {g : I → (Site → A) → ℝ} {S : Finset Site}
    {Y : (Site → A) → ℝ} {q : Letters A} {p : ℕ → Letters A}

open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)
open Carrier.Balance (Book)
open Recovery.Letter.Restart.Symmetry (Group3)
open History (Stage)
variable [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {m₀ j j₀ L₀ N : ℕ} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {o : Tier.Route A (Word A m)} {J : Word A m → Law U} {b : U → A}
    {G : Book (Word A m) U} {s : List (Stage (Word A m × U))}
    {t : Carrier.Balance.Track A o J b G} {β : Group3 →* Equiv.Perm A}
    {p₀ : Letters (Word A m)} {ι : Type} {l : Filter ι} [l.NeBot]
    {κ₀ κ₁ d E H ε : ℝ} {z : Calibration.Series β hc N H}
    {f : Experiment.Family ι A ν m}
    (h : Experiment.Supply l f t z s j₀ j L₀ κ₀ κ₁ ε d E p₀)

def floorAt (κ : ℝ) (L : ℕ) := (min 1 κ)^L / 2

theorem floorAt_pos (hκ : 0 < κ) (L : ℕ) : 0 < floorAt κ L :=
  half_pos (pow_pos (lt_min zero_lt_one hκ) _)

include h

theorem minimum_word {L : ℕ} (i : ℕ) (hL : S.card ≤ L) :
    ∀ᶠ u in l, Minimum (f.volume t u) i S (floorAt κ₁ L) := by
  refine eventually_all.mpr fun p => ?_
  have h₁ := h.evolution.path.lower i
  have h₂ := h.price
  have hp : (min 1 κ₁)^L ≤ entries (h.process.law i) S p :=
    (pow_le_pow_of_le_one (le_min zero_le_one h₂.le) (min_le_left _ _) hL).trans
      ((pow_le_pow_left₀ (le_min zero_le_one h₂.le) (min_le_right _ _) _).trans
        (h₁.entries S p))
  have h₃ : floorAt κ₁ L < Reflect.Readout.expect (h.process.law i) (wordEvent S p) := by
    rw [event_mean]
    exact (half_lt_self (pow_pos (lt_min zero_lt_one h₂) _)).trans_le hp
  exact ((at_volume h i (word_reads S p)).eventually_const_lt h₃).mono
    fun _ hu => hu.le

theorem minimum_list [Fintype I] {L : ℕ}
    (j : I → ℕ) (hL : ∀ i, (T i).card ≤ L) :
    ∀ᶠ u in l, ∀ i, Minimum (f.volume t u) (j i) (T i) (floorAt κ₁ L) :=
  eventually_all.mpr fun i => minimum_word h (j i) (hL i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Gate
end
