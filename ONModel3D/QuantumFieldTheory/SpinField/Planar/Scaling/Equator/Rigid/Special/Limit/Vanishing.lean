module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Limit.Pair
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Send the physical mesh to zero on each fixed punctured region
before shrinking the holes and expanding the exterior. The constants
multiplying the bulk error may depend on both cutoffs. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special

open Filter
open scoped Topology

theorem vanishing {f : ℝ × ℕ → ℝ} {κ ε : ℝ} (hκ : 0 < κ) (hε : 0 < ε)
    (C D X Y : ℝ) (h : ∀ᶠ L in atTop, ∃ b : ℕ → ℝ,
      Tendsto b atTop (𝓝 0) ∧ ∀ᶠ k in atTop,
        |f (L,k)| ≤ b k + C * (X/L)^κ + D * (Y/L)^ε) :
    Tendsto f (atTop.curry atTop) (𝓝 0) := by
  have hx : Tendsto (fun L : ℝ => X/L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hy : Tendsto (fun L : ℝ => Y/L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have ht := ((hx.rpow_const (Or.inr hκ.le)).const_mul C).add
    ((hy.rpow_const (Or.inr hε.le)).const_mul D)
  rw [Real.zero_rpow hκ.ne',Real.zero_rpow hε.ne',mul_zero,mul_zero,add_zero] at ht
  refine Metric.tendsto_nhds.mpr fun δ hδ => eventually_curry_iff.mpr ?_
  filter_upwards [h,ht.eventually_lt_const (half_pos hδ)] with L hl hc
  obtain ⟨b,hb,he⟩ := hl
  filter_upwards [he,hb.eventually_lt_const (half_pos hδ)] with k hk ht
  rw [Real.dist_eq,sub_zero]
  exact hk.trans_lt (by linarith only [hc,ht])

theorem second : Tendsto (Prod.snd : ℝ × ℕ → ℕ) (atTop.curry atTop) atTop :=
  tendsto_snd.mono_left curry_le_prod

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special
