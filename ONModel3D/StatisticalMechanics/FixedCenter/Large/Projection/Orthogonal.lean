module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection.Vanish

/-! Coercivity of the gradient form in the hidden radius excludes nonconstant
readings orthogonal to the drift, center-kernel/projection.md, lines
190–200. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection

open Filter MeasureTheory MvPolynomial LeeYang PhaseDiagram
open scoped InnerProductSpace Topology

variable {I : Type} [Fintype I] [DecidableEq I] {N : ℕ+} {a b : Fin N}

/-- The gradient form dominates the form weighted by the squared hidden radius. -/
def Coercive (a b : Fin N) (S : Poly I N) : Prop :=
  ∃ c > 0, ∀ φ ∈ visible I a b, c * radialForm a b φ ≤ form a b S φ

theorem norm_rot_le_form {φ : Poly I N} (hφ : φ ∈ visible I a b) {k : Fin N}
    (hk : k ∈ outside a b) (i : I) :
    ‖read (rot a k (Pi.single i 1) φ)‖ ^ 2 ≤ radialForm a b φ := by
  have hi (i : I) (k : Fin N) : Integrable (fun σ : I → Spin N =>
      ((σ i).val a ^ 2 + (σ i).val b ^ 2) * ev (pderiv (i, k) φ) σ ^ 2) (prior I N) := by
    refine (integrable_ev ((X (i, a) ^ 2 + X (i, b) ^ 2) * pderiv (i, k) φ ^ 2)).congr
      (Eventually.of_forall fun σ => ?_)
    simp
  have hn (i : I) (k : Fin N) : 0 ≤ ∫ σ : I → Spin N,
      ((σ i).val a ^ 2 + (σ i).val b ^ 2) * ev (pderiv (i, k) φ) σ ^ 2 ∂prior I N :=
    integral_nonneg fun σ => by positivity
  refine le_trans ?_ ((Finset.single_le_sum (fun k _ => hn i k) hk).trans
    (Finset.single_le_sum (f := fun i => ∑ k ∈ outside a b, ∫ σ : I → Spin N,
      ((σ i).val a ^ 2 + (σ i).val b ^ 2) * ev (pderiv (i, k) φ) σ ^ 2 ∂prior I N)
      (fun i _ => Finset.sum_nonneg fun k _ => hn i k) (Finset.mem_univ i)))
  rw [norm_read_sq]
  refine integral_mono (integrable_sq _) (hi i k) fun σ => ?_
  rw [rot_visible (mem_outside.mp hk).1.symm i (hφ i).1, ev_mul, ev_X, mul_pow]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)

theorem constant_of_orthogonal (hab : a ≠ b) {S : Poly I N} (hS : Coercive a b S)
    {y : Space I N} (hy : y ∈ invariant hab)
    (h0 : ∀ ψ ∈ visible I a b, ⟪y, lift (evC (drift a b S ψ) * weight S)⟫_ℝ = 0) (p : Poly I N) :
    ⟪y, read p⟫_ℝ = ⟪y, read (1 : Poly I N)⟫_ℝ * ∫ σ, ev p σ ∂prior I N := by
  obtain ⟨A, hv, ht, he⟩ := exists_smooth hab S hy h0
  obtain ⟨c, hc, hco⟩ := hS
  refine inner_of_fixed hab (fixed_all (a := a) fun k hk i q => ?_) p
  by_cases hkb : k = b
  · subst hkb
    obtain ⟨R, hR⟩ := (he q).exists
    rw [← hR _ (totalDegree_rot_le hab _ q), inner_rot hab, rot_hidden hab _ (hv R), map_zero,
      inner_zero_left, neg_zero]
  have hko : k ∈ outside a b := mem_outside.mpr ⟨hk, hkb⟩
  have hn : Tendsto (fun R => ‖read (rot a k (Pi.single i 1) (A R))‖) atTop (𝓝 0) := by
    have hsq : Tendsto (fun R => ‖read (rot a k (Pi.single i 1) (A R))‖ ^ 2) atTop (𝓝 0) := by
      have hd := ht.div_const c
      rw [zero_div] at hd
      refine squeeze_zero (fun R => sq_nonneg _) (fun R => ?_) hd
      rw [le_div_iff₀ hc, mul_comm]
      exact (mul_le_mul_of_nonneg_left (norm_rot_le_form (hv R) hko i) hc.le).trans (hco _ (hv R))
    have hs := hsq.sqrt
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hs
  have hl : Tendsto (fun R => ⟪read (A R), read (rot a k (Pi.single i 1) q)⟫_ℝ) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun R => ?_) (by simpa using hn.mul_const ‖read q‖)
    rw [inner_rot hk.symm, norm_neg]
    exact norm_inner_le_norm _ _
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hl
  filter_upwards [he q] with R hR
  exact (hR _ (totalDegree_rot_le hk.symm _ q)).symm

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection
end
