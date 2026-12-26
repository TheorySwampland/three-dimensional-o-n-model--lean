module

public import ONModel3D.StatisticalMechanics.LeeYang.Nonvanishing

/-! The sequence form of Hurwitz's theorem suffices for an arbitrary
filter. A frequent failure supplies a sequence of zero-free functions
with prescribed errors on an increasing family of closed disks. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Hurwitz

open Filter Metric
open scoped Topology

/-- Every neighborhood of a zero of a nonzero entire limit eventually
contains a zero of each approximating function. -/
theorem near {ι : Type*} {L : Filter ι} {F : ι → ℂ → ℂ} {f : ℂ → ℂ}
    (ht : TendstoLocallyUniformly F f L) (hF : ∀ᶠ i in L, Differentiable ℂ (F i))
    (_hf : Differentiable ℂ f) (h0 : f 0 ≠ 0) {z : ℂ} (hz : f z = 0)
    {s : Set ℂ} (hs : s ∈ 𝓝 z) : ∀ᶠ i in L, ∃ w ∈ s, F i w = 0 := by
  by_contra h
  obtain ⟨ρ,hρ,hsub⟩ := Metric.mem_nhds_iff.mp hs
  have hclose (n : ℕ) : ∀ᶠ i in L, ∀ w ∈ closedBall (0 : ℂ) (n : ℝ),
      dist (f w) (F i w) < 1 / ((n : ℝ) + 1) :=
    Metric.tendstoUniformlyOn_iff.mp (tendstoLocallyUniformly_iff_forall_isCompact.mp ht _
      (isCompact_closedBall _ _)) _ (by positivity)
  choose u hu using fun n => ((not_eventually.mp h).and_eventually (hF.and (hclose n))).exists
  have hl (r : ℝ) (_hr : 0 ≤ r) :
      TendstoUniformlyOn (fun n => F (u n)) f atTop (closedBall 0 r) := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop r),
      tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hε] with n hn hsmall w hw
    exact ((hu n).2.2 w (closedBall_subset_closedBall hn hw)).trans hsmall
  have hn : ∀ᶠ n in atTop, ∀ w ∈ ball z ρ, F (u n) w ≠ 0 :=
    Eventually.of_forall fun n w hw he => (hu n).1 ⟨w,hsub hw,he⟩
  exact StatisticalMechanics.LeeYang.limit_ne_zero isOpen_ball (fun n => (hu n).2.1)
    hl hn h0 (mem_ball_self hρ) hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Hurwitz
