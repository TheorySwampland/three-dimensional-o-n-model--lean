module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne.Curve

/-!
# The normalized shell converges to a vector

After division by the squared radius the shell has a strong limit,
uniformly in the direction. The angular excess vanishes along a
sequence of widths, so the inner product of two limits is a multiple of
the dot product of the directions and the limit is linear in them.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne

open Critical QFTInfra.Foundation QFTInfra.CFT Stress Stress.Insertion
open Critical.Interaction hiding radius
open Filter Stress.Geometry Matrix
open Stress.Insertion.Radial (Space Good state state_smooth inner_state spin conformal_spin)
open Stress.Shear (endpoints endpoints_good endpoints_smooth endpoints_fixed Direction)
open Stress.Shear.Angle (Regular Isotropic Ortho first arc e radius_e pair_e dot_e)
open scoped Topology ContDiff RealInnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ r s : ℝ} {x y v : Point 2}

/-- The shell in the units of a conserved current. -/
def normal (G : ScalarStressKernel 2 (Fin 2)) (Δ r : ℝ) (x : Point 2) : Space G Δ :=
  (r ^ 2)⁻¹ • shell G Δ r x

/-- Squared norm of the normalized shell. -/
def level (G : ScalarStressKernel 2 (Fin 2)) (Δ r : ℝ) : ℝ := ‖normal G Δ r (e 0)‖ ^ 2

/-- Infimum of the squared norm over the widths inside the ball. -/
def vectorNorm (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) : ℝ :=
  spinOneValue (fun l => Radial.spin G 4 l) Δ / squareScale Δ

theorem normal_inner (hc : G.IsConformal (fun _ => Δ)) (hr : 0 < r) (hr' : r < 1)
    (hs : 0 < s) (hs' : s < 1) (hx : radius x = 1) :
    ⟪normal G Δ r x, normal G Δ s x⟫ = level G Δ (Real.sqrt (r * s)) := by
  have hp := mul_pos hr hs
  have hz := Real.sqrt_pos.mpr hp
  have hq := Real.sq_sqrt hp.le
  have hz' : Real.sqrt (r * s) < 1 := by nlinarith [mul_lt_mul_of_pos_right hr' hs]
  have hn : ‖shell G Δ (Real.sqrt (r * s)) x‖ ^ 2 =
      ⟪shell G Δ r x, shell G Δ s x⟫ := by
    rw [← real_inner_self_eq_norm_sq, shell_inner hc hr hr' hs hs' hz hq hx hx,
      shell_inner hc hz hz' hz hz' hz (sq _) hx hx]
  rw [level, normal, normal, normal, real_inner_smul_left, real_inner_smul_right, norm_smul,
    shell_norm hc hz hz' (radius_e 0) hx, mul_pow, hn, Real.norm_eq_abs, sq_abs, hq]
  field_simp

theorem normal_sub (hc : G.IsConformal (fun _ => Δ)) (hr : 0 < r) (hr' : r < 1)
    (hs : 0 < s) (hs' : s < 1) (hx : radius x = 1) :
    ‖normal G Δ r x - normal G Δ s x‖ ^ 2 =
      level G Δ r + level G Δ s - 2 * level G Δ (Real.sqrt (r * s)) := by
  rw [norm_sub_sq_real, normal_inner hc hr hr' hs hs' hx, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, normal_inner hc hr hr' hr hr' hx,
    normal_inner hc hs hs' hs hs' hx, Real.sqrt_mul_self hr.le, Real.sqrt_mul_self hs.le]
  ring

theorem level_tendsto (hΔ : 1 / 2 < Δ) (hc : G.IsConformal (fun _ => Δ)) :
    Tendsto (level G Δ) (𝓝[>] 0) (𝓝 (vectorNorm G Δ)) := by
  have hm : ∀ (l : Fin 4 → Fin 2) (x : Config 2 4), Function.Injective x →
      G 4 (.inl ∘ l) x = (fun l => Radial.spin G 4 l : Four) l x := fun _ _ _ => rfl
  have h := (spinOne_of_conformal hΔ hc hm _ (radius_e 0)).div_const (squareScale Δ)
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (eventually_lt_nhds zero_lt_one)] with t ht ht'
  have h0 : 0 < t := ht
  rw [square_eq hc hm h0 ht' (radius_e 0), mul_div_cancel_left₀ _ (squareScale_pos Δ).ne',
    level, normal, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  field_simp

/-- The strong limit of the normalized shell. -/
def direction (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) (x : Point 2) : Space G Δ :=
  limUnder (𝓝[>] 0) fun r => normal G Δ r x

private theorem mean_tendsto :
    Tendsto (fun q : ℝ × ℝ => Real.sqrt (q.1 * q.2)) (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝[>] (0 : ℝ)) := by
  have hp : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hf : Tendsto Prod.fst (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_fst.mono_right nhdsWithin_le_nhds
    have hs : Tendsto Prod.snd (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_snd.mono_right nhdsWithin_le_nhds
    simpa using (hf.mul hs).sqrt
  · filter_upwards [tendsto_fst.eventually hp, tendsto_snd.eventually hp] with q h₁ h₂
    exact Real.sqrt_pos.mpr (mul_pos h₁ h₂)

/-- One scalar limit controls all directions at the same time. -/
theorem normal_uniform (hΔ : 1 / 2 < Δ) (hc : G.IsConformal (fun _ => Δ)) :
    TendstoUniformlyOn (normal G Δ) (direction G Δ) (𝓝[>] 0) {x | radius x = 1} := by
  have hl := level_tendsto hΔ hc
  have ht := ((hl.comp tendsto_fst).add (hl.comp tendsto_snd)).sub
    ((hl.comp mean_tendsto).const_mul 2)
  rw [show vectorNorm G Δ + vectorNorm G Δ - 2 * vectorNorm G Δ = 0 by ring] at ht
  have hw : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < 1 :=
    (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
      (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds zero_lt_one))
  have hu : UniformCauchySeqOn (normal G Δ) (𝓝[>] 0) {x | radius x = 1} := by
    intro u hu
    obtain ⟨ε, hε, hu'⟩ := Metric.mem_uniformity_dist.mp hu
    filter_upwards [tendsto_fst.eventually hw, tendsto_snd.eventually hw,
      ht.eventually_lt_const (sq_pos_of_pos hε)] with q h₁ h₂ hq x hx
    apply hu'
    apply (sq_lt_sq₀ dist_nonneg hε.le).mp
    rw [dist_eq_norm, normal_sub hc h₁.1 h₁.2 h₂.1 h₂.2 hx]
    exact hq
  exact hu.tendstoUniformlyOn_of_tendsto fun _ hx =>
    tendsto_nhds_limUnder (cauchy_map_iff_exists_tendsto.mp (hu.cauchy_map hx))

theorem normal_tendsto (hΔ : 1 / 2 < Δ) (hc : G.IsConformal (fun _ => Δ))
    (hx : radius x = 1) :
    Tendsto (fun r => normal G Δ r x) (𝓝[>] 0) (𝓝 (direction G Δ x)) :=
  (normal_uniform hΔ hc).tendsto_at hx

/-- Orthonormal coordinates in the plane of two directions. -/
theorem exists_arc (hx : radius x = 1) (hy : radius y = 1) :
    ∃ (z : Point 2) (t : ℝ), Ortho x z ∧ |t| ≤ Real.pi ∧ y = arc x z t ∧
      Real.cos t = x ⬝ᵥ y := by
  have hxx : x ⬝ᵥ x = 1 := by rw [← radius_sq, hx, one_pow]
  have hyy : y ⬝ᵥ y = 1 := by rw [← radius_sq, hy, one_pow]
  let c := x ⬝ᵥ y
  let w := y - c • x
  have hw : x ⬝ᵥ w = 0 := by simp [w, c, dotProduct_sub, dotProduct_smul, hxx]
  have hww : radius w ^ 2 = 1 - c ^ 2 := by
    rw [radius_sq]
    simp only [w, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hxx, hyy, dotProduct_comm y x]
    simp only [c]
    ring
  have hc : c ^ 2 ≤ 1 := by linarith only [hww, sq_nonneg (radius w)]
  have hc' := abs_le.mp ((sq_le_one_iff_abs_le_one c).mp hc)
  have hcos : Real.cos (Real.arccos c) = c := Real.cos_arccos hc'.1 hc'.2
  have hsin : Real.sin (Real.arccos c) = radius w := by
    rw [Real.sin_arccos, ← hww, Real.sqrt_sq (show 0 ≤ radius w from Real.sqrt_nonneg _)]
  have ht : |Real.arccos c| ≤ Real.pi := by
    rw [abs_of_nonneg (Real.arccos_nonneg c)]
    exact Real.arccos_le_pi c
  by_cases h : w = 0
  · obtain ⟨Q, hQ, he⟩ := UniqueCFT.exists_orthogonal_of_dotProduct_eq (e 0) x
      (by rw [← radius_sq, ← radius_sq, radius_e, hx])
    refine ⟨Q.mulVec (e 1), Real.arccos c, ⟨hx, (radius_mulVec hQ _).trans (radius_e 1), ?_⟩,
      ht, ?_, hcos⟩
    · rw [← he, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hQ, one_mulVec]
      exact (pair_e (by decide : (0 : Fin 3) ≠ 1)).perp
    · have hz : radius w = 0 := by rw [h]; simp [radius]
      rw [arc, hsin, hz, zero_smul, add_zero, hcos]
      exact sub_eq_zero.mp h
  · have hp := radius_pos h
    refine ⟨(radius w)⁻¹ • w, Real.arccos c, ⟨hx, ?_, ?_⟩, ht, ?_, hcos⟩
    · rw [radius_smul (inv_pos.mpr hp).le, inv_mul_cancel₀ hp.ne']
    · rw [dotProduct_smul, hw, smul_zero]
    · rw [arc, hsin, hcos, smul_inv_smul₀ hp.ne']
      exact (add_sub_cancel _ _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne
end
