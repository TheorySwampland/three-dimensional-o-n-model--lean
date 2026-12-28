module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Reduction
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

/-!
# Comparing the modular logarithms in the two Hilbert spaces

The difference between resolvent readings is exactly the squared
weighted graph distance. Equality of the integrated readings therefore
identifies both the polar image of a vector and, on a real source, the
projection of its imaginary multiple.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection

open UniqueCFT.Modular UniqueCFT.Modular.Logarithm ClosedSubmodule Complex Filter MeasureTheory Set
open scoped InnerProductSpace Topology

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {S : StandardSubspace H} {T : StandardSubspace E}
    (V : H →ₗᵢ[ℂ] E) (hu : ∀ z ∈ S.toClosedSubmodule, V z ∈ T.toClosedSubmodule)

theorem gap_one {x : H} (hx : x ∈ S.toClosedSubmodule) :
    gap S x 1 = ‖proj S.toClosedSubmodule (I • x)‖ ^ 2 / 2 := by
  have h : (fun s : ℝ => s / (1 - s + 1 * s)) = id := by funext s; simp
  rw [gap, resValue, h, cfc_id ℝ _ (transform_selfAdjoint S), ← inner_real_eq_re_inner,
    transform_apply, real_inner_smul_right, inner_add_right, proj_eq_self.mpr hx,
    real_inner_self_eq_norm_sq, real_inner_comm, proj_inner, proj_I, norm_smul, norm_I]
  ring

include hu

/-- The unit graph parameter detects the full real projection gain. -/
theorem gap_one_difference {x : H} (hx : x ∈ S.toClosedSubmodule) :
    gap T (V x) 1 - gap S x 1 =
      ‖proj T.toClosedSubmodule (V (I • x)) - V (proj S.toClosedSubmodule (I • x))‖ ^ 2 / 2 := by
  rw [gap_one (hu _ hx), gap_one hx, ← map_smul, projection_gap V hu]
  ring

theorem graph_difference (x : H) {t : ℝ} (ht : 0 < t) :
    gap T (V x) t - gap S x t =
      t * ‖V (transform S (resolver S t x)) - transform T (resolver T t (V x))‖ ^ 2 +
      ‖V (flip S (resolver S t x)) - flip T (resolver T t (V x))‖ ^ 2 := by
  have hg := transform_graph S (resolver S t x)
  have hm : Graph T (V (transform S (resolver S t x))) (V (flip S (resolver S t x))) := by
    refine ⟨by rw [← map_add]; exact hu _ hg.1, ?_⟩
    obtain ⟨v, hv, he⟩ := mem_mulI_iff.mp hg.2
    rw [← map_sub, he, map_smul]
    exact mulI_mem (hu _ hv)
  have ha := resolver_score S x ht _ _ hg
  simp only [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero, sub_zero] at ha
  have hb := resolver_score T (V x) ht _ _ hm
  rw [V.inner_map_map, V.norm_map, V.norm_map, ha] at hb
  rw [gap, gap, V.norm_map, hb]
  ring

/-- The logarithm comparison is one-sided. An upper bound by the
one-leg value forces equality almost everywhere in the resolvent. -/
theorem resolver_match (x : H)
    (hi : IntegrableOn (gap S x) (Ioi 0)) (hj : IntegrableOn (gap T (V x)) (Ioi 0))
    (he : entropy T (V x) ≤ entropy S x) :
    ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      V (flip S (resolver S t x)) = flip T (resolver T t (V x)) := by
  have hle : gap S x ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] gap T (V x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 0 < t at ht
    apply sub_nonneg.mp
    rw [graph_difference V hu x ht]
    exact add_nonneg (mul_nonneg ht.le (sq_nonneg _)) (sq_nonneg _)
  have hz := (integral_eq_iff_of_ae_le hi hj hle).mp
    (le_antisymm (integral_mono_ae hi hj hle) he)
  filter_upwards [ae_restrict_mem measurableSet_Ioi, hz] with t ht h
  change 0 < t at ht
  change gap S x t = gap T (V x) t at h
  have hd := graph_difference V hu x ht
  rw [h, sub_self] at hd
  have hn := (add_eq_zero_iff_of_nonneg (mul_nonneg ht.le (sq_nonneg _))
    (sq_nonneg _)).mp hd.symm
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hn.2))

private theorem frequent_match (x : H)
    (hi : IntegrableOn (gap S x) (Ioi 0)) (hj : IntegrableOn (gap T (V x)) (Ioi 0))
    (he : entropy T (V x) ≤ entropy S x) :
    ∃ᶠ t in 𝓝[>] (1 : ℝ), V (flip S (resolver S t x)) = flip T (resolver T t (V x)) := by
  intro hn
  obtain ⟨b, hb, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hn
  have hm : ∃ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), t ∈ Ioo 1 b := by
    rw [frequently_ae_mem_iff, Measure.restrict_apply measurableSet_Ioo,
      inter_eq_left.mpr (show Ioo (1 : ℝ) b ⊆ Ioi (0 : ℝ) from
        fun _ ht => zero_lt_one.trans ht.1), Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hb)).ne'
  obtain ⟨t, ht, ht'⟩ := (hm.and_eventually (resolver_match V hu x hi hj he)).exists
  exact hsub ht ht'

theorem polar_of_entropy (x : H)
    (hi : IntegrableOn (gap S x) (Ioi 0)) (hj : IntegrableOn (gap T (V x)) (Ioi 0))
    (he : entropy T (V x) ≤ entropy S x) : V (polar S x) = polar T (V x) :=
  polar_eq_of_frequently_resolver (S := S) (T := T) (x := x) (y := V x)
    (i := V.toContinuousLinearMap.restrictScalars ℝ) (j := ContinuousLinearMap.id ℝ E)
    (frequent_match V hu x hi hj he)

theorem projection_of_entropy {x : H} (hx : x ∈ S.toClosedSubmodule)
    (hi : IntegrableOn (gap S x) (Ioi 0)) (hj : IntegrableOn (gap T (V x)) (Ioi 0))
    (he : entropy T (V x) ≤ entropy S x) :
    proj T.toClosedSubmodule (V (I • x)) = V (proj S.toClosedSubmodule (I • x)) := by
  have hf : V (flip S x) = flip T (V x) := tendsto_nhds_unique_of_frequently_eq
    (((V.continuous.comp (flip S).continuous).tendsto _).comp (resolver_tendsto S x))
    (((flip T).continuous.tendsto _).comp (resolver_tendsto T (V x)))
    (frequent_match V hu x hi hj he)
  rw [flip_apply, flip_apply, proj_eq_self.mpr hx, proj_eq_self.mpr (hu _ hx),
    ← Complex.coe_smul, map_smul, Complex.coe_smul, map_sub] at hf
  have hd := smul_right_injective E (by norm_num : (1/2 : ℝ) ≠ 0) hf
  rw [sub_right_inj] at hd
  rw [map_smul, proj_I, proj_I, map_smul, hd]

theorem Reduces.of_entropy {C : Set H} (hc : C ⊆ S.toClosedSubmodule)
    (hd : Dense (Submodule.span ℂ C : Set H))
    (hi : ∀ x ∈ C, IntegrableOn (gap S x) (Ioi 0))
    (hj : ∀ x ∈ C, IntegrableOn (gap T (V x)) (Ioi 0))
    (he : ∀ x ∈ C, entropy T (V x) ≤ entropy S x) : Reduces V.toContinuousLinearMap S T :=
  Reduces.of_source hu hc hd fun x hx => projection_of_entropy V hu (hc hx)
    (hi x hx) (hj x hx) (he x hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection
end
