module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Terminal.Factor

/-! The terminal generating series is the ratio of the partition with
one marked strength to the original unshifted partition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Terminal

open Finset MeasureTheory PhaseDiagram Four.Stream
open Leaf (Side)
open Five.Angular (Flow)
open scoped Classical

variable {N : ℕ+} {V E : Type} {m : ℕ} {s Δ B : ℝ}

variable [Fintype V] [Fintype E] (G : Graph N V E) (t : E → ℝ) (i : Side E)

open Likelihood (bump)

theorem measurable_ratio (m : ℕ) (Δ : ℝ) : Measurable (ratio (m := m) G t i Δ) := by
  have hk : Continuous (fun z : Path N V E m => bump (G.k z true) i 1) :=
    continuous_pi fun l => ((continuous_apply l).comp (Lifted.continuous_k G true)).mul
      continuous_const
  have hc := (Lifted.continuous_rate (N := N) (V := V) (E := E) (m := m) Δ true).measurable
  exact (Chain.measurable_Z G.u G.v hk.measurable hc (measurable_const (a := t))).div
    (Chain.measurable_Z G.u G.v (Lifted.continuous_k G true).measurable hc
      (measurable_const (a := 0)))

theorem ratio_pos (hΔ : 0 < Δ) (z : Path N V E m) : 0 < ratio G t i Δ z := by
  have hk := Lifted.k_nonneg G z true
  have hc := Lifted.rate_nonneg hΔ z true
  exact div_pos (Chain.Z_pos G.u G.v (Arrow.scale_nonneg hk _ _) hc t)
    (Chain.Z_pos G.u G.v hk hc 0)

theorem hasSum_moment (hΔ : 0 < Δ) (ω : World N V E m) :
    HasSum (fun n => Likelihood.mass G Δ t n ω * Real.exp (Arrow.total n i : ℝ))
      (ratio G t i Δ (G.path Δ ω)) := by
  let z := G.path Δ ω
  let k := G.k z true
  let c := innerRate Δ z true
  have hc : 0 ≤ c := Lifted.rate_nonneg hΔ z true
  have h := (Chain.hasSum_normal G.u G.v (bump k i 1) c t).div_const
    (Chain.partition G.u G.v k c 0)
  rw [Chain.partition, Chain.partition, div_div_div_cancel_right₀ (Chain.divisor_pos hc).ne'] at h
  refine h.congr_fun fun n => ?_
  rw [Likelihood.normal_bump, one_mul, ← div_mul_eq_mul_div]
  rfl

theorem moment_eq (hΔ : 0 < Δ) (ω : World N V E m) :
    moment G t i Δ ω = ratio G t i Δ (G.path Δ ω) := (hasSum_moment G t i hΔ ω).tsum_eq

theorem moment_pos (hΔ : 0 < Δ) (ω : World N V E m) : 0 < moment G t i Δ ω :=
  (moment_eq G t i hΔ ω).symm ▸ ratio_pos G t i hΔ _

theorem ratio_film (Δ : ℝ) {r : History N V E m} (hr : Supported r)
    (θ : Frame V E m → Circle) : ratio G t i Δ (G.film r θ) =
      total G t i Δ r / Film.total G Δ r true 0 := by
  rw [ratio, Film.k_film G hr, Film.innerRate_film G Δ hr]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Terminal
end
