module

public import ONModel3D.StatisticalMechanics.CenterKernel.Comparison
public import ONModel3D.StatisticalMechanics.CenterKernel.Plan
public import ONModel3D.StatisticalMechanics.CenterKernel.Separate

/-! Initial separation under an arbitrary coupling of the strip laws,
center-kernel/rigid.md, lines 85–90, and center-kernel/latent.md, line 63. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterKernel.Comparison

open MeasureTheory

variable {N : ℕ+}

theorem start_le (c : Comparison N) (hβ : 0 ≤ c.β) {a b j₀ : ℕ} (hj : 1 ≤ j₀)
    (ha : j₀ ≤ a) (hab : a ≤ b) (hb : b+1 ≤ c.L) {δ : ℝ} (hd : 0 < δ)
    (hs : δ ≤ c.gap j₀) {π} (hπ : Plan (c.band a b) c.left c.right π) :
    δ^2/2 ≤ π.toMeasure.real {z | δ^2 ≤ c.posterior a (fillRegion (c.band a b) c.ω z.1) -
      c.posterior a (fillRegion (c.band a b) c.ω z.2)} := by
  have hl : a+1 ≤ c.L := (Nat.succ_le_succ hab).trans hb
  have hp := c.valid hβ (hj.trans ha) hl
  have hdep : DependsOn (c.posterior a) (c.band a b : Set Site) :=
    (c.depends (hj.trans ha) hl).mono (c.layer_sub_band le_rfl hab)
  let X := Pattern N (c.band a b)
  let f (z : X × X) := c.posterior a (fillRegion (c.band a b) c.ω z.1)
  let g (z : X × X) := c.posterior a (fillRegion (c.band a b) c.ω z.2)
  have hc := hp.continuous.comp (continuous_fill (c.band a b) c.ω)
  have hf : Continuous f := hc.comp continuous_fst
  have hg : Continuous g := hc.comp continuous_snd
  refine probability_gap π (hf.fun_sub hg).measurable (fun z => ?_) hd ?_
  · exact (abs_sub _ _).trans ((add_le_add (hp.bound _) (hp.bound _)).trans_eq one_add_one_eq_two)
  · refine (c.value_lower hβ hj ha hl hd hs).trans_eq ?_
    rw [value, hp.score_eq, ← hπ.integral_left c.ω hp.continuous.measurable hdep,
      ← hπ.integral_right c.ω hp.continuous.measurable hdep,
      integral_sub (hf.integrable_of_hasCompactSupport (.of_compactSpace _))
        (hg.integrable_of_hasCompactSupport (.of_compactSpace _))]

end QFTModel.ONModel3D.StatisticalMechanics.CenterKernel.Comparison
