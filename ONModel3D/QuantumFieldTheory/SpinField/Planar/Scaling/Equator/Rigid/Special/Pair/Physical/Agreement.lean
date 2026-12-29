module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Physical.Sample

/-! If short increments converge before differentiation and approximate the same readings to a uniform vanishing error, both limits agree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Physical

open Filter
open scoped Topology

theorem agreement {X : ℕ → ℝ} {Y : ℝ → ℕ → ℝ} {f b : ℝ → ℝ}
    (hb : Tendsto b (𝓝[>] 0) (𝓝 0))
    (h : ∀ᶠ u : ℝ in 𝓝[>] 0,
      Tendsto (Y u) atTop (𝓝 (f u)) ∧ ∀ᶠ i in atTop, |X i - Y u i| ≤ b u) :
    ∃ L : ℝ, Tendsto f (𝓝[>] 0) (𝓝 L) ∧ Tendsto X atTop (𝓝 L) := by
  have hc : CauchySeq X := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    have hp : 0 < ε/4 := by positivity
    obtain ⟨u,⟨hy,he⟩,hu⟩ := (h.and (hb.eventually_lt_const hp)).exists
    obtain ⟨N,hN⟩ := eventually_atTop.mp (he.and (Metric.tendsto_nhds.mp hy _ hp))
    have hd (i) (hi : N ≤ i) : dist (X i) (f u) < ε/2 := by
      have h₁ := (hN i hi).1
      rw [← Real.dist_eq] at h₁
      exact (dist_triangle _ (Y u i) _).trans_lt (by linarith only [h₁,hu,(hN i hi).2])
    refine ⟨N,fun i hi j hj => ?_⟩
    exact (dist_triangle_right _ _ _).trans_lt
      ((add_lt_add (hd i hi) (hd j hj)).trans_eq (add_halves ε))
  obtain ⟨L,hL⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨L,Metric.tendsto_nhds.mpr fun ε hε => ?_,hL⟩
  filter_upwards [h,hb.eventually_lt_const hε] with u hu he
  rw [dist_comm,Real.dist_eq]
  exact (le_of_tendsto (hL.sub hu.1).abs hu.2).trans_lt he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Physical
end
