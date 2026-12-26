module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral.Pointwise
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral.Entropy
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral.Scale
import Mathlib.Tactic

/-! Mean cost of the spectral comparison at one block scale. The error
is a bounded measurable function of the spins at every fixed coin vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral

open MeasureTheory LeeYang PhaseDiagram Moderate
open scoped Matrix

variable {I T : Type} [Fintype I] [Fintype T] {N : ℕ+} {a b : Fin N}

open Information
open Record (lattice readings continuous_dyadicAction)
open Precise (Config History posterior record)
open Variance (Tame)
variable {β s h p C D ε : ℝ} {k R : ℕ}
local notation "Λ" => DyadicTorus k
local notation "V" => (Fintype.card (DyadicTorus k) : ℝ)

/-- Allow the contraction in the trace test to depend on the entire record. -/
def Estimate (hab : a ≠ b) (β ε C : ℝ) : Prop :=
  ∀ {k : ℕ} {s h p : ℝ} {R : ℕ}, 0 ≤ s → s ≤ p → 0 < h → h ≤ p → 0 < p → p ≤ 1 →
    Record.ripple N k h ≤ p → 0 < R → p * (R:ℝ)^2 ≤ 1 →
    ∀ {Q : (DyadicTorus k → Bool) → History (DyadicTorus k) N}, Reads a b Q →
      let H := dyadicAction β a b k s h
      ∃ e : (DyadicTorus k → Bool) → Config (DyadicTorus k) N → ℝ,
        (∀ ω, Tame (e ω)) ∧ (∀ ω σ, 0 ≤ e ω σ) ∧
        (∑ ω, coin p ω * mean H (e ω)) ≤ C * Fintype.card (DyadicTorus k) * p^(1-ε) * R ∧
        ∀ ω σ, Bound (high R (transverse hab H (Q ω σ) σ)) (C*(R:ℝ)^2) (e ω σ)

/-- The independent-record entropy bound required only for the transverse coordinate. -/
def InformationBound (hab : a ≠ b) (β D : ℝ) : Prop :=
  ∀ (k : ℕ) (h s p : ℝ) (R : ℕ), 0 ≤ s → s ≤ 1 → 0 < h → h ≤ 1 →
    0 < p → p ≤ 1 → Record.ripple N k h ≤ p → (s+h)^2 ≤ Real.sqrt p →
    ∀ (hl : ∀ t : Spin N, |amp R * t.val b| ≤ 1/2),
      let B := freshGroup (lattice β a b k s h) (Compare.continuous_coordinate b) hl
      let H := dyadicAction β a b k s h
      ∑ ω, coin p ω * mean H (fun τ =>
        B.entropy (record hab (continuous_dyadicAction β a b k s h) (chosen ω) τ)) ≤
        D * Fintype.card (DyadicTorus k) * p * (1+Real.log p ^2) * Real.sqrt (p+amp R^2)

theorem chance_const {H : Config Λ N → ℝ} (hH : Continuous H) (p c : ℝ) :
    Variance.chance p H (fun _ _ => c) = c := by
  simp only [Variance.chance, LayerBridge.Capacity.mean_const hH, ← Finset.sum_mul,
    Variance.sum_coin, one_mul]

theorem chance_tickets {H : Config Λ N → ℝ} (hH : Continuous H) (p : ℝ) :
    Variance.chance p H (fun ω _ => tickets ω) = V*p := by
  simp only [Variance.chance, LayerBridge.Capacity.mean_const hH, sum_tickets]

/-- The error terms consist of the conditional entropy, the selected sites
and the uniform cost of the field and anisotropy. -/
def expense (R : ℕ) (p C : ℝ) (d : (Λ → Bool) → Config Λ N → ℝ)
    (ω : Λ → Bool) (σ : Config Λ N) : ℝ :=
  C * ((R:ℝ)^2 * d ω σ + tickets ω + V * p)

theorem expense_tame {d : (Λ → Bool) → Config Λ N → ℝ}
    (hd : ∀ ω, Tame (d ω)) (R : ℕ) (p C : ℝ) (ω : Λ → Bool) :
    Tame (expense R p C d ω) :=
  ((((hd ω).const_mul _).add (Variance.tame_const _)).add (Variance.tame_const _)).const_mul _

theorem expense_nonneg {d : (Λ → Bool) → Config Λ N → ℝ}
    (hd : ∀ ω σ, 0 ≤ d ω σ) (R : ℕ) (hp : 0 < p) (hC : 0 < C) (ω : Λ → Bool)
    (σ : Config Λ N) : 0 ≤ expense R p C d ω σ := by
  have := hd ω σ
  have := tickets_nonneg ω
  unfold expense
  positivity

theorem mean_expense {H : Config Λ N → ℝ} (hH : Continuous H)
    {d : (Λ → Bool) → Config Λ N → ℝ} (hd : ∀ ω, Tame (d ω)) (R : ℕ) (p C : ℝ) :
    Variance.chance p H (expense R p C d) =
      C * ((R:ℝ)^2 * Variance.chance p H d + V*p + V*p) := by
  have ht (ω : Λ → Bool) : Tame fun _ : Config Λ N => tickets ω := Variance.tame_const _
  have hu (ω) := (hd ω).const_mul ((R:ℝ)^2)
  unfold expense
  rw [Variance.chance_const_mul, Variance.chance_add hH (fun ω => (hu ω).add (ht ω))
    (fun _ => Variance.tame_const _), Variance.chance_add hH hu ht, Variance.chance_const_mul,
    chance_tickets hH, chance_const hH]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral
end
