module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Rank.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral.Input

/-! Apply the deterministic comparison to the actual posterior
in the pressure window. The same conclusion holds when the record is
selected adaptively. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Rank

open Filter PhaseDiagram Moderate
open Finset
open scoped Topology

open Variance (chance Tame)
open Upper (slack probability)
open Precise (Config History)
open Spectral (transverse)

variable {N : ℕ+} {a b : Fin N} {β : ℝ}

/-- Matrix budgets integrated under the original law of the record. -/
def Conclusion {T : Type} [Fintype T] [DecidableEq T] (p L M : ℝ) (H : Config T N → ℝ)
    (K : (T → Bool) → Config T N → Matrix T T ℝ) : Prop :=
  ∃ U V E F : Outcome T N,
    (∀ ω, Tame (U ω)) ∧ (∀ ω, Tame (V ω)) ∧ (∀ ω, Tame (E ω)) ∧ (∀ ω, Tame (F ω)) ∧
    (∀ ω σ, Upper.Normal (K ω σ) (U ω σ) (V ω σ)) ∧
    (∀ ω σ, Upper.Groups (K ω σ) M L (E ω σ) (F ω σ)) ∧
    chance p H U ≤ L^30 / √p * Fintype.card T ∧
    chance p H V ≤ L^30 * p * Fintype.card T ∧
    chance p H E ≤ L^30 * p * Fintype.card T ∧
    chance p H F ≤ L^30 / M^2 * Fintype.card T

theorem window (hab : a ≠ b) (hβ : 0 < β) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ᶠ k : ℕ in atTop, ∀ s h, Pressure.Window β a b k u s h →
      ∀ α ∈ Set.Icc (1:ℝ) 1.6, ∀ M : ℝ, u^α ≤ M → M ≤ 2 * u^α →
      ∀ {Q : (DyadicTorus k → Bool) → History (DyadicTorus k) N}, Reads a b Q →
        Conclusion (probability u α) (slack u) M (dyadicAction β a b k s h)
          (fun ω σ => transverse hab (dyadicAction β a b k s h) (Q ω σ) σ) := by
  filter_upwards [suitable, Spectral.adaptive_input hab hβ] with u hs hu
  filter_upwards [hu] with k hk s h hw α ha M hm hm' Q hQ
  have hH := Record.continuous_dyadicAction β a b k s h
  exact result (hs α ha M hm hm') hH
    (fun ω σ => Spectral.transverse_posSemidef hab hH (Q ω σ) σ)
    (fun ω σ => Spectral.transverse_diag hab hH (Q ω σ) σ) (hk s h hw α ha hQ)

theorem bound (hab : a ≠ b) (hβ : 0 < β) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ᶠ k : ℕ in atTop, ∀ s h, Pressure.Window β a b k u s h →
      ∀ α ∈ Set.Icc (1:ℝ) 1.6, ∀ M : ℝ, u^α ≤ M → M ≤ 2 * u^α →
        Conclusion (probability u α) (slack u) M (dyadicAction β a b k s h)
          (fun ω σ => transverse hab (dyadicAction β a b k s h) (chosen ω) σ) := by
  filter_upwards [window hab hβ] with u hu
  filter_upwards [hu] with k hk s h hw α ha M hm hm'
  exact hk s h hw α ha M hm hm' (Spectral.reads_chosen a b)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Rank
end
