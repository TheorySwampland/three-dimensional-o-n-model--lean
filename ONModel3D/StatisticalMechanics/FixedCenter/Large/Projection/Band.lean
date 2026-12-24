module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection.Space
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection.Growth

/-! The gradient form of the projected law expanded in powers of the action,
center-kernel/projection.md, lines 160–200. Every term changes the degree
by a bounded amount. The angular average of the hidden axis supplies the
second power of the hidden radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection

open MeasureTheory MvPolynomial LeeYang PhaseDiagram
open scoped InnerProductSpace

variable {I : Type} [Fintype I] [DecidableEq I] {N : ℕ+} {a b : Fin N} {φ ψ S : Poly I N}

/-- The visible axes. -/
def outside (a b : Fin N) : Finset (Fin N) := Finset.univ.filter fun k => k ≠ a ∧ k ≠ b

theorem mem_outside {k : Fin N} : k ∈ outside a b ↔ k ≠ a ∧ k ≠ b := by simp [outside]

/-- One term of the gradient form. -/
def band (a b : Fin N) (S : Poly I N) (D : ℕ) (φ ψ : Poly I N) : ℝ :=
  (D.factorial : ℝ)⁻¹ * ∑ i, ∑ k ∈ outside a b,
    ∫ σ, ev (X (i, a) * (pderiv (i, k) φ * pderiv (i, k) ψ) * S ^ D) σ ∂prior I N

/-- The adjoint of one term. -/
def drop (a b : Fin N) (S : Poly I N) (D : ℕ) (ψ : Poly I N) : Poly I N :=
  -((D.factorial : ℝ)⁻¹ • ∑ i, ∑ k ∈ outside a b, rot a k (Pi.single i 1) (pderiv (i, k) ψ * S ^ D))

omit [DecidableEq I] in
theorem integral_ev_neg (p : Poly I N) : ∫ σ, ev (-p) σ ∂prior I N = -∫ σ, ev p σ ∂prior I N := by
  simp only [ev_neg, integral_neg]

omit [DecidableEq I] in
theorem integral_ev_sum {ι : Type*} (s : Finset ι) (p : ι → Poly I N) :
    ∫ σ, ev (∑ k ∈ s, p k) σ ∂prior I N = ∑ k ∈ s, ∫ σ, ev (p k) σ ∂prior I N := by
  simp only [ev_sum]
  exact integral_finsetSum _ fun k _ => integrable_ev _

theorem integral_visible_rot {k : Fin N} (hk : k ≠ a) (hφ : φ ∈ visible I a b) (i : I)
    (q : Poly I N) : ∫ σ, ev (φ * rot a k (Pi.single i 1) q) σ ∂prior I N =
      -∫ σ, ev (X (i, a) * pderiv (i, k) φ * q) σ ∂prior I N := by
  have h := integral_rot hk.symm (Pi.single i 1) (φ * q)
  rw [Derivation.leibniz, rot_visible hk.symm i (hφ i).1, smul_eq_mul, smul_eq_mul,
    integral_ev_add, mul_comm q] at h
  linarith only [h]

theorem inner_drop (S : Poly I N) (D : ℕ) (hφ : φ ∈ visible I a b) (ψ : Poly I N) :
    ⟪read φ, read (drop a b S D ψ)⟫_ℝ = band a b S D φ ψ := by
  rw [inner_read]
  simp only [← ev_mul]
  rw [drop, mul_neg, integral_ev_neg, mul_smul_comm, integral_ev_smul, Finset.mul_sum,
    integral_ev_sum, band, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, integral_ev_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [integral_visible_rot (mem_outside.mp hk).1 hφ, neg_neg]
  exact integral_congr_ev fun σ => by simp only [ev_mul]; ring

omit [DecidableEq I] in
theorem band_comm (S : Poly I N) (D : ℕ) (φ ψ : Poly I N) :
    band a b S D φ ψ = band a b S D ψ φ := by
  simp only [band, mul_comm (pderiv _ φ)]

theorem totalDegree_drop {d l : ℕ} (hS : S.totalDegree ≤ d) (D : ℕ) (hψ : ψ.totalDegree ≤ l) :
    (drop a b S D ψ).totalDegree ≤ l + D * d := by
  rw [drop, totalDegree_neg]
  refine (totalDegree_smul_le _ _).trans (totalDegree_finsetSum_le fun i _ =>
    totalDegree_finsetSum_le fun k hk => ?_)
  refine (totalDegree_rot_le (mem_outside.mp hk).1.symm _ _).trans ((totalDegree_mul _ _).trans ?_)
  refine add_le_add ((totalDegree_pderiv_le _ _).trans ((Nat.sub_le _ _).trans hψ)) ?_
  exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hS)

omit [DecidableEq I] in
theorem integral_abs_mul_le (F G : C(I → Spin N, ℝ)) :
    ∫ σ, |F σ| * |G σ| ∂prior I N ≤ ‖lift F‖ * ‖lift G‖ := by
  have h (F : C(I → Spin N, ℝ)) : ‖lift |F|‖ = ‖lift F‖ := by
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
    rw [norm_lift_sq, norm_lift_sq]
    exact integral_congr_ae (ae_of_all _ fun σ => sq_abs _)
  have hi := real_inner_le_norm (lift |F|) (lift |G|)
  rwa [inner_lift, h, h] at hi

theorem norm_read_rot_le {k : Fin N} {n : ℕ} (hk : a ≠ k) (i : I) (hφ : φ.totalDegree ≤ n) :
    ‖read (rot a k (Pi.single i 1) φ)‖ ≤ n * ‖read φ‖ := by
  have hr (i' : I) : |(Pi.single i 1 : I → ℝ) i'| ≤ 1 := by
    by_cases h : i' = i
    · subst h
      simp
    · simp [Pi.single_eq_of_ne h]
  have h := integral_rot_sq_le hk hr hφ
  rw [← norm_read_sq, ← norm_read_sq, ← mul_pow] at h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h

/-- The hidden radius controls both rotations into the visible axis. -/
theorem integral_radius_le {k : Fin N} {n m : ℕ} (hk : k ≠ a ∧ k ≠ b) (i : I)
    (hφ : φ ∈ visible I a b) (hψ : ψ ∈ visible I a b)
    (hn : φ.totalDegree ≤ n) (hm : ψ.totalDegree ≤ m) :
    ∫ σ, ((σ i).val a ^ 2 + (σ i).val b ^ 2) *
      (|ev (pderiv (i, k) φ) σ| * |ev (pderiv (i, k) ψ) σ|) ∂prior I N ≤
      2 * ((n * m) * (‖read φ‖ * ‖read ψ‖)) := by
  have h (c : Fin N) (hc : c ≠ k) (hp : pderiv (i, c) φ = 0) (hq : pderiv (i, c) ψ = 0) :
      ∫ σ, |ev (rot c k (Pi.single i 1) φ) σ| * |ev (rot c k (Pi.single i 1) ψ) σ| ∂prior I N ≤
        (n * m) * (‖read φ‖ * ‖read ψ‖) := by
    refine (integral_abs_mul_le (evC _) (evC _)).trans ?_
    refine (mul_le_mul (norm_read_rot_le hc i hn) (norm_read_rot_le hc i hm) (norm_nonneg _)
      (by positivity)).trans_eq (by ring)
  have ha := h a hk.1.symm (hφ i).1 (hψ i).1
  have hb := h b hk.2.symm (hφ i).2 (hψ i).2
  rw [two_mul]
  refine le_trans (le_of_eq ?_) (add_le_add ha hb)
  have hi (c : Fin N) : Integrable (fun σ => |ev (rot c k (Pi.single i 1) φ) σ| *
      |ev (rot c k (Pi.single i 1) ψ) σ|) (prior I N) :=
    ((continuous_ev _).abs.mul (continuous_ev _).abs).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [← integral_add (hi a) (hi b)]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  simp only [rot_visible hk.1.symm i (hφ i).1, rot_visible hk.1.symm i (hψ i).1,
    rot_visible hk.2.symm i (hφ i).2, rot_visible hk.2.symm i (hψ i).2, ev_mul, ev_X, abs_mul]
  rw [← sq_abs ((σ i).val a), ← sq_abs ((σ i).val b)]
  ring

theorem band_term (hab : a ≠ b) (i : I) {V : Poly I N} (hV : V ∈ visible I a b) (S : Poly I N)
    (D : ℕ) : ∫ σ, ev (X (i, a) * V * S ^ D) σ ∂prior I N =
      -(D * ∫ σ, ev (X (i, b) * V * (S ^ (D - 1) * rot a b (Pi.single i 1) S)) σ ∂prior I N) := by
  have h := integral_rot hab (Pi.single i 1) (X (i, b) * (V * S ^ D))
  simp only [Derivation.leibniz, Derivation.leibniz_pow, rot_X_target, rot_hidden hab _ hV,
    Pi.single_eq_same, map_one, one_mul, smul_eq_mul, mul_zero, add_zero, nsmul_eq_mul] at h
  rw [integral_ev_add] at h
  have h1 : ∫ σ, ev (V * S ^ D * X (i, a)) σ ∂prior I N =
      ∫ σ, ev (X (i, a) * V * S ^ D) σ ∂prior I N :=
    integral_congr_ev fun σ => by simp only [ev_mul]; ring
  have h2 : ∫ σ, ev (X (i, b) * (V * ((D : Poly I N) * (S ^ (D - 1) * rot a b (Pi.single i 1) S)))) σ
      ∂prior I N = D * ∫ σ, ev (X (i, b) * V * (S ^ (D - 1) * rot a b (Pi.single i 1) S)) σ
        ∂prior I N := by
    rw [← integral_ev_smul]
    refine integral_congr_ev fun σ => ?_
    have hD : ev (D : Poly I N) σ = D := map_natCast _ D
    simp only [ev_mul, ev_smul, hD]
    ring
  rw [h1, h2] at h
  linarith only [h]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection
end
