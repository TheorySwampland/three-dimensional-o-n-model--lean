module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Range.Application
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Cost.Dyadic

/-! Selection of the sampling scale throughout the upper window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Range

open Moderate Upper PhaseDiagram
open Variance (Tame chance)
open scoped Topology

variable {N : ℕ+} {k : ℕ} {a b c d : Fin N} {β h s u α M : ℝ}
open Filter

theorem selection (hab : a ≠ b) (hβ : 0 < β) :
    ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ᶠ k in atTop, ∀ s h, Pressure.Window β a b k u s h →
      u ^ (1.6 : ℝ) ≤ level β a b k s h →
        ∃ p t : ℝ, 0 < p ∧ p ≤ 1 / 2 ∧ h = p * t ∧ 0 < t ∧ t ≤ 1 ∧
          let H := dyadicAction β a b k s h
          let M := level β a b k s h
          let n : ℝ := Fintype.card (DyadicTorus k)
          let L := slack u
          let D := Cost.data hab H t L
          L * (chance p H (fun ω τ => expense h t M (D ω τ)) + u ^ 10 * n) ≤
            Pressure.goal u * n := by
  filter_upwards [large, Rank.suitable, Spectral.reading hab hβ, Spectral.input hab hβ,
    Sign.eventually_small, eventually_nhdsWithin_of_eventually_nhds
      (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with u hL hr hx hi hs hu
  filter_upwards [hx, hi] with k hx' hi' s h w hm
  obtain ⟨α, r⟩ := numeric hL hu w hm
  have hα : α ∈ Set.Icc (1 : ℝ) 1.6 := ⟨r.αlo, r.αhi⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hx' s h w α hα r.lower r.upper
  have ht := r.geometry.tpos
  have hL' : 8 ≤ slack u := by linarith only [hL]
  refine ⟨probability u α, h / probability u α, r.ppos, r.half hu,
    (mul_div_cancel₀ _ r.ppos.ne').symm, ht,
    r.geometry.tle.trans (r.geometry.cube.trans r.geometry.zle), ?_⟩
  exact application hab r (Record.continuous_dyadicAction β a b k s h)
    (hr α hα _ r.lower r.upper) (hi' s h w α hα) h₁ h₂ h₃ h₄
    (Cost.tame_expense hab hβ w ht hL' _) (Cost.basic hab hβ w _ _)
    (Cost.sample hab hβ w ht hL') (Cost.columns hab hβ w hs _)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Range
end
