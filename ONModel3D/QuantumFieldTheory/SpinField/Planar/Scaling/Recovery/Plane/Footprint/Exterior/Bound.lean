module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Transport.Space

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Footprint.Exterior

open Filter MeasureTheory Transport
open scoped RealInnerProductSpace Topology

variable {Ξ Ω : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω]
    {ρ : Measure Ξ} {μ : Measure Ω} [IsFiniteMeasure μ]
    {G : Ξ → Ω} (hg : MeasurePreserving G ρ μ)

private theorem clipped_test {a b C : ℝ} (hb : |b| ≤ C) :
    b * (a - max (-C) (min C a)) ≤ max (-C) (min C a) * (a - max (-C) (min C a)) := by
  by_cases h : a ≤ C
  · rw [min_eq_right h]
    by_cases h' : -C ≤ a
    · rw [max_eq_right h',sub_self,mul_zero,mul_zero]
    rw [max_eq_left (not_le.mp h').le]
    exact mul_le_mul_of_nonpos_right (abs_le.mp hb).1 (sub_nonpos.mpr (not_le.mp h').le)
  rw [min_eq_left (not_le.mp h).le,
    max_eq_right ((abs_le.mp hb).1.trans (abs_le.mp hb).2)]
  exact mul_le_mul_of_nonneg_right (abs_le.mp hb).2 (sub_nonneg.mpr (not_le.mp h).le)

/-- Testing against the excess over the clipped limit preserves the
pointwise bound even when weak convergence is tested only on the field. -/
theorem bounded {U : Filter ℕ} [U.NeBot] {C : ℝ} (hC : 0 ≤ C)
    {f : ℕ → Lp ℝ 2 ρ} {y : Lp ℝ 2 μ}
    (hf : ∀ᶠ i in U, ∀ᵐ ξ ∂ρ, |f i ξ| ≤ C)
    (hw : ∀ x : Lp ℝ 2 μ, Tendsto (fun i => ⟪embed hg x,f i⟫) U (𝓝 ⟪x,y⟫)) :
    ∀ᵐ ω ∂μ, |y ω| ≤ C := by
  let g := fun ω => max (-C) (min C (y ω))
  have hb (ω : Ω) : |g ω| ≤ C :=
    abs_le.mpr ⟨le_max_left _ _,max_le (neg_nonpos.mpr hC |>.trans hC) (min_le_left _ _)⟩
  have hm : MemLp g 2 μ :=
    MemLp.of_bound (measurable_const.max (measurable_const.min (Lp.stronglyMeasurable y).measurable)
      |>.aestronglyMeasurable) C (.of_forall fun ω => (Real.norm_eq_abs _).trans_le (hb ω))
  let z := hm.toLp g
  have hi : ⟪y - z,y⟫ ≤ ⟪y - z,z⟫ := by
    apply le_of_tendsto (hw (y-z))
    filter_upwards [hf] with i hi
    rw [← (embed hg).inner_map_map (y-z) z,← sub_nonpos,← inner_sub_right,L2.inner_def]
    apply integral_nonpos_of_ae
    filter_upwards [hi,Lp.coeFn_sub (f i) (embed hg z),Lp.coeFn_compMeasurePreserving (y-z) hg,
      hg.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_sub y z),
      embedded hg hm.coeFn_toLp,hg.quasiMeasurePreserving.ae_eq_comp hm.coeFn_toLp]
      with ξ hξ he hu hv hg' hz
    change z (G ξ) = g (G ξ) at hz
    simp only [Real.inner_apply,he,show embed hg (y-z) ξ = _ from hu,hv,
      Pi.sub_apply,show embed hg z ξ = _ from hg',hz,Function.comp_apply,
      Pi.zero_apply]
    rw [mul_comm,sub_mul,sub_nonpos]
    exact clipped_test (a := y (G ξ)) hξ
  rw [← sub_nonpos,← inner_sub_right,real_inner_self_eq_norm_sq] at hi
  have hy := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm hi (sq_nonneg _))))
  rw [hy]
  exact hm.coeFn_toLp.mono fun ω he => he ▸ hb ω

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Footprint.Exterior
end
