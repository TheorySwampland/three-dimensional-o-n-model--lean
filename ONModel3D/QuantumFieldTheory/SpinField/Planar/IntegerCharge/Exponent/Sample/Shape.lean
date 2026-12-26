module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample.Setup

/-! A common scale bounds the height and support of the four tests.
Each test has its own ball on which it is bounded below. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample

open Critical Filter QFTInfra.Foundation
open scoped Topology

private theorem one_test {f : RealTest} (hf : IsProbabilityTest f) :
    ∀ᶠ D : ℝ in atTop, (∀ x, f x ≤ D) ∧ (∀ x, f x ≠ 0 → ‖x‖ ≤ D) ∧
      ∃ p : Point 2, ‖p‖ ≤ D ∧ ∀ x, ‖x-p‖ ≤ 1/D → 1/D ≤ f x := by
  obtain ⟨C,hC⟩ := hf.1.exists_bound_of_continuous f.continuous
  obtain ⟨R,hR⟩ := hf.1.isCompact.isBounded.subset_closedBall 0
  have hp : ∃ p, 0 < f p := by
    by_contra! h
    have he (x) := le_antisymm (h x) (hf.2.1 x)
    have hm := hf.2.2
    simp [he] at hm
  obtain ⟨p,hp⟩ := hp
  obtain ⟨a,ha,hap⟩ := exists_between hp
  have hn : {x | a < f x} ∈ 𝓝 p := f.continuous.continuousAt (lt_mem_nhds hap)
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hn
  have ht : ∀ᶠ D : ℝ in atTop, 1/D < min a r := by
    simp only [one_div]
    exact tendsto_inv_atTop_zero.eventually (gt_mem_nhds (lt_min ha hr))
  filter_upwards [eventually_ge_atTop C,eventually_ge_atTop R,eventually_ge_atTop ‖p‖,ht]
      with D hD hR' hp' ht'
  refine ⟨fun x => ?_,fun x hx => ?_,p,hp',fun x hx => ?_⟩
  · simpa [Real.norm_eq_abs,abs_of_nonneg (hf.2.1 x)] using (hC x).trans hD
  · have := Metric.mem_closedBall.mp (hR (subset_tsupport f (Function.mem_support.mpr hx)))
    rw [dist_zero_right] at this
    exact this.trans hR'
  · have hx' : x ∈ Metric.closedBall p r := by
      rw [Metric.mem_closedBall,dist_eq_norm]
      exact hx.trans (ht'.le.trans (min_le_right ..))
    exact (ht'.le.trans (min_le_left ..)).trans (show a < f x from hs hx').le

private theorem shape_at_top {f : Fin 2 → RealTest} (hf : ∀ l, IsProbabilityTest (f l)) :
    ∀ᶠ D : ℝ in atTop, Shape D f := by
  filter_upwards [eventually_all.mpr (fun l => one_test (hf l))] with D h
  exact ⟨fun l => (hf l).2.1,fun l => (h l).1,fun l => (h l).2.1,fun l => (h l).2.2⟩

theorem shapes {f g : Fin 2 → RealTest} (hf : ∀ i, IsProbabilityTest (f i))
    (hg : ∀ i, IsProbabilityTest (g i)) :
    ∃ (D : ℝ) (b : ℕ), 1 ≤ D ∧ 2 ≤ b ∧ 64 * D^2 ≤ (2:ℝ)^b ∧ Shape D f ∧ Shape D g := by
  obtain ⟨D,hD,hf',hg'⟩ := ((eventually_ge_atTop 1).and
    ((shape_at_top hf).and (shape_at_top hg))).exists
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  obtain ⟨b,hb,hb'⟩ := ((eventually_ge_atTop 2).and (ht.eventually
    (eventually_ge_atTop (64*D^2)))).exists
  exact ⟨D,b,hD,hb,hb',hf',hg'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample
