module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.Average.Homogeneous
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-! Uniform convergence of the scale averages on compact rings, from
equicontinuity and finitely many centres, summable/laplacian.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

variable {D : Site → ℝ} {P : ℕ → ℕ → ℝ} {U : Ultrafilter ℕ} {a : ℝ}

theorem blend_uniform (h : Decaying D) (hP : Slow (energy D) P) (hU : (U : Filter ℕ) ≤ atTop)
    (ha : 0 < a) {S : Set (Point 2)} (hS : IsCompact S) (hSa : ∀ x ∈ S, ∃ k, a ≤ |x k|)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in (U : Filter ℕ), ∀ x ∈ S, |blend D P n x - blow D P U x| ≤ ε := by
  obtain ⟨C,hC,η,hη,he⟩ := blend_close h hP ha
  obtain ⟨B,hB,hb⟩ := blow_close h hP hU ha
  obtain ⟨δ,hδ,hδa,h1,h2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ a/4 ∧ C * δ ≤ ε/4 ∧ B * δ ≤ ε/4 := by
    refine ⟨min (a/4) (ε/(4*(C+B+1))), by positivity, min_le_left _ _, ?_, ?_⟩
    all_goals
      have h0 := min_le_right (a/4) (ε/(4*(C+B+1)))
      rw [le_div_iff₀ (by positivity)] at h0
      have h3 : 0 < min (a/4) (ε/(4*(C+B+1))) := by positivity
      nlinarith [mul_nonneg hC h3.le, mul_nonneg hB h3.le]
  obtain ⟨T,hTS,hT,hcov⟩ := finite_cover_balls_of_compact hS hδ
  have hne x (hx : x ∈ S) : x ≠ 0 := by
    rintro rfl
    obtain ⟨k,hk⟩ := hSa _ hx
    simp only [Pi.zero_apply, abs_zero] at hk
    linarith
  have h3 : ∀ᶠ n in (U : Filter ℕ), ∀ c ∈ T, |blend D P n c - blow D P U c| ≤ ε/4 :=
    (eventually_all_finite hT).2 fun c hc => by
      have := (tendsto_blend h hP hU (hne c (hTS hc))).eventually
        (Metric.closedBall_mem_nhds _ (show 0 < ε/4 by positivity))
      simpa [Real.dist_eq] using this
  filter_upwards [h3, hU he, hU (hη.eventually (ge_mem_nhds (show 0 < ε/4 by positivity)))]
    with n h3 h4 h5 x hx
  obtain ⟨c,hc,hxc⟩ := Set.mem_iUnion₂.1 (hcov hx)
  have hcx k : |c k - x k| ≤ δ := by
    rw [← Real.dist_eq, dist_comm]; exact (dist_le_pi_dist x c k).trans hxc.le
  have h6 := h4 δ c x hδ.le hδa (hSa c (hTS hc)) hcx
  have h7 := hb δ c x hδ.le hδa (hSa c (hTS hc)) hcx
  have h8 := h3 c hc
  rw [abs_le] at *
  constructor <;> linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy
end
