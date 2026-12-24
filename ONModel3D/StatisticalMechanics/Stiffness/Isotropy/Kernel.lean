module

public import ONModel3D.Definition.SpinSpectrum
public import ONModel3D.StatisticalMechanics.Stiffness.Isotropy.Profile

/-! Scaling limits of the symmetric conserved current symbol. The structure
records cubic covariance, conservation, a scale-invariant modulus of
continuity, the profiles across coordinate and diagonal mirrors, and the
constant value on the diagonal of the plane perpendicular to the current. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Isotropy

open Filter
open scoped Topology

/-- The response to a twist across the plane `x₀ = x₁`. -/
def flux (M : Momentum → Fin 3 → Fin 3 → ℝ) (k : Momentum) : ℝ :=
  M k 0 0 + M k 1 1 - 2 * M k 0 1

/-- Properties shared by all limits `F (t κ)` of the twist symbols as `t ↓ 0`. -/
structure IsCurrentLimit (M : Momentum → Fin 3 → Fin 3 → ℝ) (ρ : ℝ) : Prop where
  turn : ∀ (π : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℝ), (∀ i, ε i = 1 ∨ ε i = -1) →
    ∀ k l m, M k (π l) (π m) = ε l * ε m * M (fun i => ε i * k (π i)) l m
  symm : ∀ k i j, M k i j = M k j i
  closed : ∀ k j, ∑ i, k i * M k i j = 0
  modulus : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ k l : Momentum, k ≠ 0 →
    momentumSq (l - k) ≤ δ * momentumSq k → ∀ i j, |M l i j - M k i j| ≤ ε
  axis : ∀ p q : ℝ, p ≠ 0 ∨ q ≠ 0 → IsProfile fun ω => M ![ω, p, q] 0 0
  diagonal : ∀ a b : ℝ, a ≠ 0 ∨ b ≠ 0 → IsProfile fun ω => flux M ![a + ω, a - ω, b]
  tangent : ∀ q : ℝ, q ≠ 0 → MonotoneOn (fun p => M ![0, p, q] 0 0) (Set.Ioi 0)
  level : ∀ t : ℝ, 0 < t → M ![0, t, t] 0 0 = ρ

variable {M : Momentum → Fin 3 → Fin 3 → ℝ} {ρ : ℝ}

theorem momentumSq_vec (x y z : ℝ) : momentumSq ![x, y, z] = x^2 + y^2 + z^2 := by
  simp [momentumSq, Fin.sum_univ_three]

theorem momentumSq_pos {k : Momentum} (hk : k ≠ 0) : 0 < momentumSq k := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩

theorem momentum_eta (k : Momentum) : k = ![k 0, k 1, k 2] := by
  funext i
  fin_cases i <;> rfl

namespace IsCurrentLimit

variable (h : IsCurrentLimit M ρ)

include h

theorem perm (π : Equiv.Perm (Fin 3)) (k : Momentum) (l m : Fin 3) :
    M k (π l) (π m) = M (fun i => k (π i)) l m := by
  simpa using h.turn π (fun _ => 1) (fun _ => .inl rfl) k l m

theorem swap01 (x y z : ℝ) (l m : Fin 3) :
    M ![x, y, z] (Equiv.swap 0 1 l) (Equiv.swap 0 1 m) = M ![y, x, z] l m := by
  rw [h.perm]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem swap02 (x y z : ℝ) (l m : Fin 3) :
    M ![x, y, z] (Equiv.swap 0 2 l) (Equiv.swap 0 2 m) = M ![z, y, x] l m := by
  rw [h.perm]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem swap12 (x y z : ℝ) (l m : Fin 3) :
    M ![x, y, z] (Equiv.swap 1 2 l) (Equiv.swap 1 2 m) = M ![x, z, y] l m := by
  rw [h.perm]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem sign (ε : Fin 3 → ℝ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) (x y z : ℝ) (l m : Fin 3) :
    M ![x, y, z] l m = ε l * ε m * M ![ε 0 * x, ε 1 * y, ε 2 * z] l m := by
  have := h.turn (Equiv.refl _) ε hε ![x, y, z] l m
  rw [Equiv.refl_apply, Equiv.refl_apply] at this
  rw [this]
  congr 2
  funext i
  fin_cases i <;> rfl

theorem flip0 (x y z : ℝ) (l m : Fin 3) :
    M ![-x, y, z] l m = (![-1, 1, 1] : Fin 3 → ℝ) l * (![-1, 1, 1] : Fin 3 → ℝ) m *
      M ![x, y, z] l m := by
  simpa using h.sign ![-1, 1, 1] (by intro i; fin_cases i <;> simp) (-x) y z l m

theorem flip1 (x y z : ℝ) (l m : Fin 3) :
    M ![x, -y, z] l m = (![1, -1, 1] : Fin 3 → ℝ) l * (![1, -1, 1] : Fin 3 → ℝ) m *
      M ![x, y, z] l m := by
  simpa using h.sign ![1, -1, 1] (by intro i; fin_cases i <;> simp) x (-y) z l m

theorem flip2 (x y z : ℝ) (l m : Fin 3) :
    M ![x, y, -z] l m = (![1, 1, -1] : Fin 3 → ℝ) l * (![1, 1, -1] : Fin 3 → ℝ) m *
      M ![x, y, z] l m := by
  simpa using h.sign ![1, 1, -1] (by intro i; fin_cases i <;> simp) x y (-z) l m

theorem closed_vec (x y z : ℝ) (j : Fin 3) :
    x * M ![x, y, z] 0 j + y * M ![x, y, z] 1 j + z * M ![x, y, z] 2 j = 0 := by
  simpa [Fin.sum_univ_three] using h.closed ![x, y, z] j

/-- The limit is continuous away from the origin. -/
theorem tendsto_near {k : Momentum} (hk : k ≠ 0) (v : Momentum) (i j : Fin 3) :
    Tendsto (fun s : ℝ => M (k + s • v) i j) (𝓝 0) (𝓝 (M k i j)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hm⟩ := h.modulus (ε / 2) (half_pos hε)
  have hs : Tendsto (fun s : ℝ => momentumSq (s • v)) (𝓝 0) (𝓝 0) := by
    have : Continuous fun s : ℝ => momentumSq (s • v) := by
      unfold momentumSq
      fun_prop
    simpa [momentumSq] using this.tendsto 0
  filter_upwards [hs.eventually (ge_mem_nhds (mul_pos hδ (momentumSq_pos hk)))] with s hs
  rw [Real.dist_eq]
  exact (hm k _ hk (by rwa [add_sub_cancel_left]) i j).trans_lt (half_lt_self hε)

/-- Bounded transverse displacements are negligible at large momentum. -/
theorem tendsto_far {n : Momentum} (hn : n ≠ 0) (q : Momentum) (i j : Fin 3) :
    Tendsto (fun ω : ℝ => M (ω • n + q) i j - M (ω • n) i j) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hm⟩ := h.modulus (ε / 2) (half_pos hε)
  have hs : Tendsto (fun ω : ℝ => ω^2 * (δ * momentumSq n)) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).atTop_mul_const (mul_pos hδ (momentumSq_pos hn))
  filter_upwards [hs.eventually_ge_atTop (momentumSq q), eventually_gt_atTop 0] with ω hω h₀
  rw [dist_zero_right, Real.norm_eq_abs]
  refine (hm (ω • n) _ (smul_ne_zero h₀.ne' hn) ?_ i j).trans_lt (half_lt_self hε)
  rw [add_sub_cancel_left]
  refine hω.trans_eq ?_
  simp only [momentumSq, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  ring

end IsCurrentLimit

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Isotropy
end
