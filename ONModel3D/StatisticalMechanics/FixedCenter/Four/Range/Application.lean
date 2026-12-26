module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Range.Estimate
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Rank.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral.Input
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral.Reading
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Cost.Input

/-! Application of the spectral bounds to the direct sample prices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Range

open Moderate Upper PhaseDiagram
open Variance (Tame chance)
open scoped Topology

variable {N : ℕ+} {k : ℕ} {a b c d : Fin N} {β h s u α M : ℝ}
local notation "Λ" => DyadicTorus k
local notation "V₀" => (Fintype.card (DyadicTorus k) : ℝ)

theorem application (hab : a ≠ b) (r : Numeric u α M h)
    {H : Cost.Space N Λ → ℝ} (hH : Continuous H)
    (hr : Rank.Suitable (probability u α) (slack u) M)
    (hi : Rank.Input (probability u α) (slack u) H
      (fun ω τ => Spectral.transverse hab H (chosen ω) τ)) :
    let p := probability u α
    let t := h / p
    let L := slack u
    let D := Cost.data hab H t L
    (∀ ω, Tame (fun τ => tail M (D ω τ).x)) →
    (∀ ω, Tame (fun τ => ∑ i, (D ω τ).A i)) →
    chance p H (fun ω τ => tail M (D ω τ).x) ≤ L ^ 30 * p / M ^ 2 * V₀ →
    chance p H (fun ω τ => ∑ i, (D ω τ).A i) ≤ 2 * u ^ 4 * V₀ →
    (∀ ω, Tame (fun τ => expense h t M (D ω τ))) →
    (∀ ω τ, Basic (D ω τ) h) →
    (∀ ω τ, Sample (D ω τ) t L) →
    (∀ ω τ, Columns (D ω τ) u L) →
    L * (chance p H (fun ω τ => expense h t M (D ω τ)) + u ^ 10 * V₀) ≤
      Pressure.goal u * V₀ := by
  intro p t L D hx ha hX hA ht hb hs hc
  obtain ⟨U, V, E, F, hu, hv, he, hf, hn, hg, hU, hV, hE, hF⟩ :=
    Rank.result hr hH
      (fun ω τ => Spectral.transverse_posSemidef hab hH (chosen ω) τ)
      (fun ω τ => Spectral.transverse_diag hab hH (chosen ω) τ) hi
  have h₁ (ω τ) : Control (D ω τ) u h M (cutoff u α) t L :=
    ⟨r.geometry, r.hpos, hb ω τ, hs ω τ, hc ω τ⟩
  have h₂ (ω τ) : samplingError h (D ω τ) = 0 := by
    simp [samplingError, D, Cost.data]
  refine r.balanced (Nat.cast_nonneg _) hU hV hE hF hA hX ?_
  exact estimate_chance r.ppos r.punit r.spos (by positivity) hH hu hv he hf
    ha hx ht h₁ h₂ hn hg

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Range
end
