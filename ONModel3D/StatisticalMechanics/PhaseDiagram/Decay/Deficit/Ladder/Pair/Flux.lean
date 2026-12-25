module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low.Kernel
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Heat

/-! The two corrected tables in the algebra of their slots. The increment splits into the full
noise and quadratic drift, the exact correction for the extra signal alone, and a mixed remainder.
See positive/companion.md (3) and the discrete remainder in work/deficit.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder

open Finset Table.Partition Table.Partition.Series
open MeasureTheory
open Report (Record sign)

namespace Pair

variable {J : Type} [DecidableEq J] (p : Finset J → Prop) [DecidablePred p]

/-- The quadratic drift in terms of the full noise coefficient `H`, prior to division by the
variance of the report. -/
def flux (b Γ H : Series J ℝ) : Series J ℝ :=
  cut p b * H + const (1/2) * ((cut p b * cut p b - cut p (cut p b * cut p b)) * Γ)

/-- The exact correction left by the extra signal after removing its linear term and restoring
its quadratic drift. Every term contains at least two factors from the extra signal. -/
def extra (θ σ : ℝ) (d Γ : Series J ℝ) : Series J ℝ :=
  (factor p θ d - 1 + const θ * cut p d - const (θ*σ) * (factor p θ d - 1)) * Γ +
    flux p d Γ (-(const σ * Γ) - cut p d * Γ)

theorem subtract_noise (θ σ : ℝ) (b d Γ H Z : Series J ℝ) :
    Z - Γ - const θ * H + flux p b Γ H - extra p θ σ d Γ =
      Z - factor p θ d * (Γ - const (θ*σ) * Γ) -
        (const θ * (H - (-(const σ * Γ) - cut p d * Γ)) -
          (flux p b Γ H - flux p d Γ (-(const σ * Γ) - cut p d * Γ))) := by
  rw [extra, map_mul]
  ring

theorem pure_hereditary {I I' : Type} : Hereditary (Table.Partition.Pure : Finset (I ⊕ I') → Prop) :=
  fun _ _ h h' => ⟨fun i hi j hj => h'.1 i (h hi) j (h hj),(card_le_card h).trans h'.2⟩

end Pair

namespace Walk

variable {Ω V : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K : ℕ} (T : Walk μ K)
  (Q : V → Ω → ℝ) (k : Fin K) (ξ : Record K) (a b : Entry V)

/-- The slot type of a pair of entries. -/
abbrev Joint (a b : Entry V) := Fin a.1 ⊕ Fin b.1

/-- The corrected pair, with coefficients on every subset of the slots. -/
def pairSeries : Series (Joint a b) ℝ :=
  T.double Table.Partition.Pure (fun _ => 1) (slots Q a b) k.val ξ

/-- The full noise before division by the variance of the report. -/
def heatSeries : Series (Joint a b) ℝ :=
  noiseTerm Table.Partition.Pure (T.drift k ξ)
    (moments (T.mean k.val ξ) (fun _ => 1) (slots Q a b))
    (moments (T.mean k.val ξ) (T.signal k ξ) (slots Q a b))
    (moments (T.wide k.val ξ) (fun _ => 1) (slots Q a b))
    (moments (T.wide k.val ξ) (T.raw k ξ) (slots Q a b))

/-- The replies to a signal, including all orders prior to the cut. -/
def replySeries (r : Ω → ℝ) : Series (Joint a b) ℝ :=
  slope (T.mean k.val ξ r) (moments (T.mean k.val ξ) (fun _ => 1) (slots Q a b))
    (moments (T.mean k.val ξ) r (slots Q a b))

/-- The principal drift in the pair table. -/
def fluxTable : ℝ := Pair.flux Table.Partition.Pure (T.replySeries Q k ξ a b (T.signal k ξ))
  (T.pairSeries Q k ξ a b) (T.heatSeries Q k ξ a b) univ

/-- The correction due to the extra part `v` of the signal alone. -/
def extraTable (v : Ω → ℝ) : ℝ :=
  Pair.extra Table.Partition.Pure (T.strength k ξ) (T.mean k.val ξ v)
    (T.replySeries Q k ξ a b v) (T.pairSeries Q k ξ a b) univ

/-- The part of the step which still contains the small gain but is at least cubic. -/
def mixedTable (v : Ω → ℝ) : ℝ :=
  T.rest Q (sign (ξ k) - T.drift k ξ) k ξ a b + T.fluxTable Q k ξ a b - T.extraTable Q k ξ a b v

theorem rest_eq (v : Ω → ℝ) :
    T.rest Q (sign (ξ k) - T.drift k ξ) k ξ a b =
      -T.fluxTable Q k ξ a b + T.extraTable Q k ξ a b v + T.mixedTable Q k ξ a b v := by
  rw [mixedTable]
  ring

theorem heatSeries_univ : T.heat Q k ξ a b = T.heatSeries Q k ξ a b univ / (1 - T.drift k ξ ^ 2) :=
  rfl

variable {Q}

theorem tame_slots (hQ : ∀ x, Tame μ (Q x)) (i : Joint a b) : Tame μ (slots Q a b i) := by
  rcases i with i | i <;> exact hQ _

theorem pairSeries_univ (hQ : ∀ x, Tame μ (Q x)) :
    T.pairSeries Q k ξ a b univ = T.pairTable Q k.val ξ a b := T.double_univ k.val ξ hQ a.2 b.2

end Walk

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder
end
