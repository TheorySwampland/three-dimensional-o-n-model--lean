module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Likelihood.Definition

/-! The common normalization makes summation over labels recover the
full angular tilt. These formulas hold even when some radii vanish. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Likelihood

open Finset MeasureTheory PhaseDiagram Four.Stream
open Leaf (Side corner)
open Five.Angular (Flow)
open scoped Classical

variable {N : ℕ+} {V E : Type} {m : ℕ} {Δ b C K R d : ℝ}

variable [Fintype V] [Fintype E] (G : Graph N V E)

theorem measurable_mass (Δ : ℝ) (t : E → ℝ) (n : Flow (Side E)) :
    Measurable (mass (m := m) G Δ t n) := by
  have hp := (Convert.continuous_path G m Δ).measurable
  have hk := (Lifted.continuous_k G true).measurable.comp hp
  have hc := (Lifted.continuous_rate Δ true).measurable.comp hp
  exact (Chain.measurable_normal G.u G.v hk hc (measurable_const (a := t)) n).div
    (Chain.measurable_partition G.u G.v hk hc (measurable_const (a := 0)))

theorem mass_nonneg (hΔ : 0 < Δ) (t : E → ℝ) (n : Flow (Side E)) (ω : World N V E m) :
    0 ≤ mass G Δ t n ω := by
  have hk := Lifted.k_nonneg G (G.path Δ ω) true
  have hc := Lifted.rate_nonneg hΔ (G.path Δ ω) true
  exact div_nonneg (Chain.normal_nonneg G.u G.v hk hc t n)
    (Chain.partition_pos G.u G.v hk hc 0).le

theorem mass_eq (hΔ : 0 < Δ) (t : E → ℝ) (n : Flow (Side E)) (ω : World N V E m) :
    mass G Δ t n ω =
      G.ratio Δ t (G.path Δ ω) *
        Chain.law G.u G.v (G.k (G.path Δ ω) true) (innerRate Δ (G.path Δ ω) true) t n := by
  have hk := Lifted.k_nonneg G (G.path Δ ω) true
  have hc := Lifted.rate_nonneg hΔ (G.path Δ ω) true
  dsimp only [mass]
  rw [Graph.ratio, Chain.ratio_eq _ _ _ hc, Chain.law,
    div_mul_eq_mul_div, mul_div_cancel₀ _ (Chain.partition_pos G.u G.v hk hc t).ne']

theorem hasSum_mass (hΔ : 0 < Δ) (t : E → ℝ) (ω : World N V E m) :
    HasSum (fun n => mass G Δ t n ω) (G.ratio Δ t (G.path Δ ω)) := by
  have hk := Lifted.k_nonneg G (G.path Δ ω) true
  have hc := Lifted.rate_nonneg hΔ (G.path Δ ω) true
  have h := (Chain.hasSum_law G.u G.v hk hc t).mul_left (G.ratio Δ t (G.path Δ ω))
  rw [mul_one] at h
  exact h.congr_fun fun n => mass_eq G hΔ t n ω

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Likelihood
end
