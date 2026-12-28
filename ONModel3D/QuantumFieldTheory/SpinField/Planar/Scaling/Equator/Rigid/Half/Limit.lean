module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Half.Orbit
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! Remove the low-frequency cutoff uniformly on the whole closed
strip. The resulting comparison uses scalar analytic data, without
assuming a trajectory belongs to the modular domain in the interior. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Half

open Complex Filter UniqueCFT.Modular UniqueCFT.Modular.Borchers UniqueCFT.Modular.Inclusion
open scoped Real Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {S : StandardSubspace E} {X : ℂ → E}

theorem pairing_limit (h : Bounded X) (hx : ∀ t : ℝ, X t ∈ S.toClosedSubmodule) :
    ∃ f : ℂ → ℂ, Bounded f ∧
      (∀ t : ℝ, f t = ⟪X t, motion S t (X 0)⟫_ℂ) ∧
      (∀ t : ℝ, f (t + π * I) = ⟪motion S t (polar S (X 0)), X (t + π * I)⟫_ℂ) := by
  let f := fun z => limUnder atTop (fun n => pairing S X n z)
  have hc := pairing_close h hx
  have ht (z : ℂ) (hz : z ∈ strip) :
      Tendsto (fun n => pairing S X n z) atTop (𝓝 (f z)) :=
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hc.cauchySeq hz))
  have hu := hc.tendstoUniformlyOn_of_tendsto ht
  have hd := (hu.mono (interior_le.trans punctured_le)).tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall fun n => (pairing_bounded S h n).diff) interior_open
  have he := hu.continuousOn (Frequently.of_forall fun n => (pairing_bounded S h n).continuous)
  refine ⟨f, ?_, ?_, ?_⟩
  · obtain ⟨B, _, hB⟩ := h.bound
    refine Bounded.of_bound hd he (B := B * ‖X 0‖) fun z hz =>
      le_of_tendsto' (ht z hz).norm fun n => (pairing_bounded S h n).maximum ?_ ?_ hz
    · intro t
      rw [pairing_lower hx]
      apply (norm_inner_le_norm ..).trans
      rw [(motion S _).norm_map]
      exact mul_le_mul (hB _ (base_point t)) (low_contract _ _ _) (norm_nonneg _)
        ((norm_nonneg _).trans (hB _ (base_point t)))
    intro t
    rw [pairing_upper, mul_comm B]
    apply (norm_inner_le_norm ..).trans
    rw [(motion S _).norm_map]
    have hv := low_contract S n (polar S (X 0))
    rw [(polar S).norm_map] at hv
    exact mul_le_mul hv (hB _ (top_point t)) (norm_nonneg _) (norm_nonneg _)
  · intro t
    refine tendsto_nhds_unique (ht _ (base_point t)) ?_
    simp only [pairing_lower hx]
    exact tendsto_const_nhds.inner (𝕜 := ℂ)
      (((motion S t).continuous.tendsto _).comp (low_tendsto S (X 0)))
  intro t
  refine tendsto_nhds_unique (ht _ (top_point t)) ?_
  simp only [pairing_upper]
  exact (((motion S t).continuous.tendsto _).comp
    (low_tendsto S (polar S (X 0)))).inner (𝕜 := ℂ) tendsto_const_nhds

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Half
