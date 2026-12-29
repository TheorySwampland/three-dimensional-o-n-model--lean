module

public import UniqueCFT.Entropy.Kosaki.GermRegion

/-! A bounded family of moving observations may be tested just against
the magnetic bulk. The projection of any resulting weak limit is local. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Contact

open Filter Submodule
open UniqueCFT.Entropy.Kosaki (GermLimit)
open scoped RealInnerProductSpace Topology

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {J : E →ₗᵢ[ℝ] H} {P : Submodule ℝ E} [P.HasOrthogonalProjection]
    {Q : ℕ → Submodule ℝ H} [∀ n, (Q n).HasOrthogonalProjection]
    {ι : Type*} {l : Filter ι} [l.NeBot] {k : ι → ℕ} {C : ℝ} {f : ι → H} {y : E}

theorem weak (h : GermLimit J P Q) (hk : Tendsto k l atTop)
    (hb : ∀ᶠ i in l, ‖f i‖ ≤ C) (hf : ∀ᶠ i in l, f i ∈ Q (k i))
    (hw : ∀ x : E, Tendsto (fun i => ⟪J x, f i⟫) l (𝓝 ⟪x, y⟫)) :
    y ∈ P := by
  let z := y - P.starProjection y
  have hz : P.starProjection z = 0 := by
    unfold z
    rw [map_sub,starProjection_eq_self_iff.mpr (P.starProjection_apply_mem y),sub_self]
  have ht := (h (tendsto_const_nhds (x := J z))).comp hk
  rw [hz,map_zero] at ht
  have hv : Tendsto (fun i => ⟪J z, f i⟫) l (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    have hs := ht.norm.mul_const C
    rw [norm_zero,zero_mul] at hs
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hs
    filter_upwards [hb,hf] with i hi hi'
    rw [← starProjection_eq_self_iff.mpr hi',← inner_starProjection_left_eq_right,Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hi (norm_nonneg _))
  have h0 : ⟪z, y⟫ = 0 := tendsto_nhds_unique (hw z) hv
  have he : ⟪z, z⟫ = 0 := by
    change ⟪z, y - P.starProjection y⟫ = 0
    rw [inner_sub_right,h0,show ⟪z, P.starProjection y⟫ = 0 from
      starProjection_inner_eq_zero y _ (P.starProjection_apply_mem y),sub_zero]
  exact starProjection_eq_self_iff.mp (sub_eq_zero.mp (inner_self_eq_zero.mp he)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Contact
end
