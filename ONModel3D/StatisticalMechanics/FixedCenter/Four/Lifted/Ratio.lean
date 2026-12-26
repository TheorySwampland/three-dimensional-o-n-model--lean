module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Film.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Convert.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Projection.Image
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Projection.Support

/-! Measurability and the doubled-field bounds on the complete record,
including paths which visit zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Lifted

open Finset MeasureTheory PhaseDiagram Four.Stream
open scoped ComplexConjugate

variable {N : ℕ+} {V E : Type} {m : ℕ} {s Δ B : ℝ}

theorem continuous_radii (l : Branch E) :
    Continuous (fun z : Path N V E m => fun j => ‖z.2 l j‖) :=
  continuous_pi fun j => ((continuous_apply j).comp ((continuous_apply l).comp continuous_snd)).norm

theorem continuous_rate (Δ : ℝ) (p : Bool) :
    Continuous (fun z : Path N V E m => innerRate Δ z p) :=
  continuous_pi fun a => (((continuous_apply a.2).comp (continuous_radii (a.1,p))).mul
    ((Polar.continuous_prev a.2).comp (continuous_radii (a.1,p)))).div_const Δ

theorem continuous_k (G : Graph N V E) (p : Bool) :
    Continuous (fun z : Path N V E m => G.k z p) :=
  continuous_pi fun i => ((continuous_apply (i,p)).comp (G.continuous_drift.comp
    continuous_fst)).norm.mul (Polar.continuous_last.comp (continuous_radii (i,p)))

theorem k_nonneg (G : Graph N V E) (z : Path N V E m) (p : Bool) : 0 ≤ G.k z p := by
  intro i
  refine mul_nonneg (norm_nonneg _) ?_
  unfold Polar.last
  split
  · exact norm_nonneg _
  · exact zero_le_one

theorem rate_nonneg (hΔ : 0 < Δ) (z : Path N V E m) (p : Bool) : 0 ≤ innerRate Δ z p :=
  fun a => Polar.rate_nonneg hΔ.le (fun _ => norm_nonneg _) a.2

variable [Fintype V] [Fintype E] (G : Graph N V E) (t : E → ℝ)

theorem measurable_ratio (m : ℕ) (Δ : ℝ) : Measurable (G.ratio (m := m) Δ t) :=
  Chain.measurable_ratio G.u G.v (continuous_k G true).measurable
    (continuous_rate Δ true).measurable measurable_const

theorem ratio_one (hΔ : 0 < Δ) (z : Path N V E m) : 1 ≤ G.ratio Δ t z :=
  Chain.one_le_ratio G.u G.v (k_nonneg G z true) (rate_nonneg hΔ z true) t

theorem ratio_pos (hΔ : 0 < Δ) (z : Path N V E m) : 0 < G.ratio Δ t z :=
  zero_lt_one.trans_le (ratio_one G t hΔ z)

theorem ratio_four (hΔ : 0 < Δ) (z : Path N V E m) :
    (G.ratio Δ t z)^4 ≤ G.ratio Δ (fun e => 2*t e) z :=
  Chain.ratio_double G.u G.v (k_nonneg G z true) (rate_nonneg hΔ z true) t

theorem ratio_sq (hΔ : 0 < Δ) (z : Path N V E m) :
    (G.ratio Δ t z)^2 ≤ G.ratio Δ (fun e => 2*t e) z :=
  (pow_le_pow_right₀ (ratio_one G t hΔ z) (by decide : 2 ≤ 4)).trans (ratio_four G t hΔ z)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Lifted
end
