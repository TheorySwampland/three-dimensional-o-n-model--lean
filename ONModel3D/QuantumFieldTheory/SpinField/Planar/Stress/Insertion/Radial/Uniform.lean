module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Compact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Profile

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Geometry
open Filter MeasureTheory
open scoped Topology ContDiff

namespace Insertion.Radial

/-! A single limit of the four-point profile controls simultaneous changes
of width on every compact family of separated magnetic spectators. -/

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ B r h t : ℝ} {n : ℕ}

def difference (G : ScalarStressKernel 2 (Fin 2)) (Δ B : ℝ) (A : Tensor) (h t : ℝ) : ℝ :=
  profile G Δ B A A (h ^ 2) + profile G Δ B A A (t ^ 2) - 2 * profile G Δ B A A (t * h)

theorem split_sub_sq_le (hc : G.IsConformal (fun _ => Δ))
    (hh : 0 < h) (hh' : h < 1) (ht : 0 < t) (ht' : t < 1)
    (A : Tensor) (B : ℝ) (l : Fin n → Fin 2) {y : Config 2 n} (hy : Function.Injective y)
    (hd : ∀ i, 1 < radius (y i)) :
    (splitStress G Δ B h A 0 (.inl ∘ l) y - splitStress G Δ B t A 0 (.inl ∘ l) y) ^ 2 ≤
      difference G Δ B A h t * majorant G Δ l y := by
  rw [move_response hc hh hh' A B l hy hd, move_response hc ht ht' A B l hy hd,
    ← mul_sub, mul_pow, majorant_eq G Δ l hy hd, mul_left_comm (difference _ _ _ _ _ _)]
  have he := Shear.response_sub_sq_le hc (face hh hh') (coefficient Δ B h A)
    (face ht ht') (coefficient Δ B t A) (external l hy hd)
  rw [product_face hc, product_face hc, product_face hc, ← pow_two h, ← pow_two t] at he
  exact mul_le_mul_of_nonneg_left he (sq_nonneg _)

private theorem width_product (hr : 0 < r) :
    Tendsto (fun q : ℝ × ℝ => (r * q.2) * (r * q.1))
      (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝[>] (0 : ℝ)) := by
  have h := tendsto_width hr
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hu := h.mono_right nhdsWithin_le_nhds
    have hs : Tendsto Prod.snd (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝[>] 0) := tendsto_snd
    have hf : Tendsto Prod.fst (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝[>] 0) := tendsto_fst
    simpa only [Function.comp_def, zero_mul] using (hu.comp hs).mul (hu.comp hf)
  · have hp : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
    filter_upwards [tendsto_fst.eventually hp, tendsto_snd.eventually hp] with q ha hb
    exact mul_pos (mul_pos hr hb) (mul_pos hr ha)

theorem tendsto_difference (hr : 0 < r) (A : Tensor)
    (hlim : ∃ c : ℝ, Tendsto (profile G Δ B A A) (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun q : ℝ × ℝ => difference G Δ B A (r * q.1) (r * q.2))
      (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 0) := by
  obtain ⟨c, h⟩ := hlim
  have ht := h.comp (tendsto_width_square hr)
  have hp := h.comp (width_product hr)
  have hs := ((ht.comp tendsto_fst).add (ht.comp tendsto_snd)).sub (hp.const_mul 2)
  rw [show c + c - 2 * c = 0 by ring] at hs
  exact hs

theorem uniform_cauchy (hc : G.IsConformal (fun _ => Δ)) (A : Tensor)
    (hlim : ∃ c : ℝ, Tendsto (profile G Δ B A A) (𝓝[>] 0) (𝓝 c))
    (l : Fin n → Fin 2) {L : Set (Point 2 × Config 2 n)} (hL : IsCompact L)
    (hd : ∀ p ∈ L, Function.Injective (Fin.cons p.1 p.2)) :
    UniformCauchySeqOn (fun h (p : Point 2 × Config 2 n) =>
      splitStress G Δ B h A p.1 (.inl ∘ l) p.2) (𝓝[>] 0) L := by
  obtain ⟨r, hr, hext⟩ := chart_size hL hd
  obtain ⟨C, hC⟩ := compact_majorant hc hL hr hd hext l
  let c := r⁻¹ ^ (-(n : ℝ) * Δ - 3)
  have ht := (((tendsto_difference hr A hlim).norm.mul_const C).const_mul (c ^ 2))
  rw [norm_zero, zero_mul, mul_zero] at ht
  have hw : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h ∧ r * h < 1 :=
    (show ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h from self_mem_nhdsWithin).and (narrow_width hr)
  intro u hu
  obtain ⟨ε, hε, hu'⟩ := Metric.mem_uniformity_dist.mp hu
  filter_upwards [tendsto_fst.eventually hw, tendsto_snd.eventually hw,
    ht.eventually_lt_const (sq_pos_of_pos hε)] with q hx hy hq p hp
  have hi := (Fin.cons_injective_iff.mp (hd p hp)).2
  have hb := split_sub_sq_le hc (mul_pos hr hx.1) hx.2 (mul_pos hr hy.1) hy.2 A B l
    (magnify_injective hr hi) (hext p hp)
  apply hu'
  apply (sq_lt_sq₀ dist_nonneg hε.le).mp
  rw [Real.dist_eq, sq_abs, normalized_split hc hr hx.1 hx.2 A B l p hi (hext p hp),
    normalized_split hc hr hy.1 hy.2 A B l p hi (hext p hp), ← mul_sub, mul_pow]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hb.trans ?_) (sq_nonneg _)) hq
  refine (le_abs_self _).trans ?_
  rw [abs_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hC p hp) (norm_nonneg _)

/-- Uniform convergence on distinct compact configurations follows from a
four-spin profile limit. The spectators may have arbitrary colors and order. -/
theorem uniform_split (hc : G.IsConformal (fun _ => Δ)) (A : Tensor)
    (hlim : ∃ c : ℝ, Tendsto (profile G Δ B A A) (𝓝[>] 0) (𝓝 c))
    (l : Fin n → Fin 2) {L : Set (Point 2 × Config 2 n)} (hL : IsCompact L)
    (hd : ∀ p ∈ L, Function.Injective (Fin.cons p.1 p.2)) :
    TendstoUniformlyOn (fun h (p : Point 2 × Config 2 n) =>
      splitStress G Δ B h A p.1 (.inl ∘ l) p.2)
      (fun p => limUnder (𝓝[>] 0) (fun h => splitStress G Δ B h A p.1 (.inl ∘ l) p.2))
      (𝓝[>] 0) L := by
  have h := uniform_cauchy hc A hlim l hL hd
  exact h.tendstoUniformlyOn_of_tendsto fun _ hp =>
    tendsto_nhds_limUnder (cauchy_map_iff_exists_tendsto.mp (h.cauchy_map hp))

end Insertion.Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
