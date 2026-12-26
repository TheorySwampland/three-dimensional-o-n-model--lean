module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil.Response

/-! Following the ray (w,t w) turns the two-source pencil into the
series of a varying positive window. Joint continuity on this ray gives
local uniform convergence, hence continuity of the first parameter. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil

open Critical Collision Branch Filter
open scoped Topology

theorem entire_ray {F : Family} (h : Entire F) : Entire (ray F) where
  continuous := h.continuous.comp (continuous_fst.prodMk (continuous_snd.mul continuous_fst))
  curve hU _ _ hu hv := h.curve hU hu (hv.mul hu)

theorem ray_tendsto {ι : Type*} {L : Filter ι} {F : ι → Family} {G : Family}
    (ht : TendstoLocallyUniformly F G L) :
    TendstoLocallyUniformly (fun i => ray (F i)) (ray G) L :=
  ht.comp (fun p : ℂ × ℂ => (p.1, p.2 * p.1))
    (continuous_fst.prodMk (continuous_snd.mul continuous_fst))

variable {μ : FieldLaw 2} {A : Source} {f : RealTest}

theorem series_vary_tendsto (hm : RegularLaw μ) (ha : Valid A) (hf : Window f) :
    TendstoLocallyUniformly (fun t : ℝ => series μ (vary A f t)) (series μ A) (𝓝[>] 0) := by
  obtain ⟨C,hC,hb⟩ := bound_self hm ha hf
  let H := ray (value (coeff μ A f))
  have hc : Continuous H := (entire_ray (hb.entire hC)).continuous
  have ht : TendstoLocallyUniformly (fun (t : ℝ) (w : ℂ) => H (w,t))
      (fun w => H (w,0)) (𝓝[>] 0) := by
    refine tendstoLocallyUniformly_iff_forall_tendsto.mpr fun w => ?_
    have hu : Tendsto (Prod.fst : ℝ × ℂ → ℝ) (𝓝[>] 0 ×ˢ 𝓝 w) (𝓝 0) :=
      tendsto_fst.mono_right nhdsWithin_le_nhds
    have hw : Tendsto (Prod.snd : ℝ × ℂ → ℂ) (𝓝[>] 0 ×ˢ 𝓝 w) (𝓝 w) := tendsto_snd
    have hv : Tendsto (fun p : ℝ × ℂ => (p.1 : ℂ)) (𝓝[>] 0 ×ˢ 𝓝 w) (𝓝 0) := by
      simpa only [Complex.ofReal_zero] using hu.ofReal
    exact (((hc.tendsto (w,0)).comp (hw.prodMk_nhds tendsto_const_nhds)).prodMk_nhds
      ((hc.tendsto (w,0)).comp (hw.prodMk_nhds hv))).mono_right (nhds_le_uniformity _)
  have hz (w : ℂ) : H (w,0) = series μ A w := by
    simpa [H, vary] using ray_eq hm ha hf (le_refl 0) w
  refine (ht.congr_right hz).congr_inseparable ?_
  filter_upwards [self_mem_nhdsWithin] with t ht w
  exact Inseparable.of_eq (ray_eq hm ha hf (le_of_lt ht) w)

theorem first_vary_tendsto (hm : RegularLaw μ) (ha : Valid A) (hf : Window f) :
    Tendsto (fun t : ℝ => first μ (vary A f t)) (𝓝[>] 0) (𝓝 (first μ A)) :=
  first_of_series hm ha (eventually_mem_nhdsWithin.mono fun _ ht => valid_vary ha hf (le_of_lt ht))
    (series_vary_tendsto hm ha hf)

theorem position_vary_tendsto (hm : RegularLaw μ) (ha : Valid A) (hf : Window f)
    (hp : 0 < first μ A) :
    Tendsto (fun t : ℝ => position μ (vary A f t)) (𝓝[>] 0) (𝓝 (position μ A)) :=
  position_tendsto (first_vary_tendsto hm ha hf) hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil
