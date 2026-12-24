module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection.Parts
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial.Positive

/-! Integration by parts on the sphere of one site. The rotations of one axis
into all others give the divergence of the tangential part of that axis,
uniform-phase-diagram/arm/radial.md, lines 18–45. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial

open MeasureTheory MvPolynomial LeeYang PhaseDiagram
open Projection

variable {I : Type} [Fintype I] [DecidableEq I] {N : ℕ+} {a b c : Fin N}

/-- The radial derivative at one site. -/
def euler (i : I) (p : Poly I N) : Poly I N := ∑ k, X (i, k) * pderiv (i, k) p

omit [Fintype I] [DecidableEq I] in
theorem sum_sq (σ : I → Spin N) (i : I) : ∑ k, (σ i).val k ^ 2 = 1 := by
  have := norm_eq_of_mem_sphere (σ i)
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at this
  simpa only [Real.norm_eq_abs, sq_abs] using this

omit [DecidableEq I] in
theorem total_congr {S p q : Poly I N} (h : ∀ σ, ev p σ = ev q σ) : total S p = total S q :=
  integral_congr_ae (ae_of_all _ fun σ => by dsimp only; rw [h])

omit [DecidableEq I] in
theorem total_C_mul (S : Poly I N) (r : ℝ) (p : Poly I N) : total S (C r * p) = r * total S p := by
  simp only [total, ev_mul, ev_C, mul_assoc, integral_const_mul]

theorem total_stokes (S p : Poly I N) (i : I) (c : Fin N) :
    ((N : ℕ) - 1 : ℝ) * total S (X (i, c) * p) + total S (X (i, c) * euler i p) -
      total S (pderiv (i, c) p) + total S (p * (X (i, c) * euler i S - pderiv (i, c) S)) = 0 := by
  let q (k : Fin N) : Poly I N := X (i, c) * p + X (i, k) * (X (i, c) * pderiv (i, k) p -
    X (i, k) * pderiv (i, c) p) + X (i, k) * p * (X (i, c) * pderiv (i, k) S -
      X (i, k) * pderiv (i, c) S)
  have hr (k : Fin N) (hk : k ∈ Finset.univ.erase c) : total S (q k) = 0 := by
    have hck := (Finset.ne_of_mem_erase hk).symm
    rw [← total_rot hck (Pi.single i 1) S (X (i, k) * p)]
    congr 1
    rw [Derivation.leibniz, rot_single hck, rot_X_target, rot_single hck, Pi.single_eq_same,
      map_one, one_mul, smul_eq_mul, smul_eq_mul]
    ring
  have hs := Finset.sum_eq_zero hr
  rw [← total_sum] at hs
  have hc : total S (q c) = total S (X (i, c) * p) := by
    congr 1
    simp only [q]
    ring
  have hall : total S (∑ k, q k) = total S (X (i, c) * p) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c), total_add, hc, hs, add_zero]
  have he : total S (∑ k, q k) = total S (C (N : ℝ) * (X (i, c) * p) + (X (i, c) * euler i p -
      pderiv (i, c) p) + p * (X (i, c) * euler i S - pderiv (i, c) S)) := by
    refine total_congr fun σ => ?_
    have h1 := sum_sq σ i
    simp only [q, euler, ev_sum, ev_add, ev_sub, ev_mul, ev_X, ev_C, Finset.sum_add_distrib]
    have e1 : ∑ k, (σ i).val k * ((σ i).val c * ev (pderiv (i, k) p) σ -
        (σ i).val k * ev (pderiv (i, c) p) σ) = (σ i).val c * ∑ k, (σ i).val k *
          ev (pderiv (i, k) p) σ - (∑ k, (σ i).val k ^ 2) * ev (pderiv (i, c) p) σ := by
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    have e2 : ∑ k, (σ i).val k * ev p σ * ((σ i).val c * ev (pderiv (i, k) S) σ -
        (σ i).val k * ev (pderiv (i, c) S) σ) = ev p σ * ((σ i).val c * ∑ k, (σ i).val k *
          ev (pderiv (i, k) S) σ - (∑ k, (σ i).val k ^ 2) * ev (pderiv (i, c) S) σ) := by
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [e1, e2, h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hall, total_add, total_add, total_sub, total_C_mul] at he
  linarith only [he]

/-- A polynomial which does not contain the spin at one site. -/
def Free (i : I) (p : Poly I N) : Prop := ∀ k, pderiv (i, k) p = 0

omit [Fintype I] [DecidableEq I] in
theorem Free.euler {i : I} {p : Poly I N} (hp : Free i p) : euler i p = 0 :=
  Finset.sum_eq_zero fun k _ => by rw [hp k, mul_zero]

omit [Fintype I] [DecidableEq I] in
theorem Free.mul {i : I} {p q : Poly I N} (hp : Free i p) (hq : Free i q) : Free i (p * q) :=
  fun k => by rw [Derivation.leibniz, hp k, hq k, smul_zero, smul_zero, add_zero]

omit [Fintype I] [DecidableEq I] in
theorem Free.add {i : I} {p q : Poly I N} (hp : Free i p) (hq : Free i q) : Free i (p + q) :=
  fun k => by rw [map_add, hp k, hq k, add_zero]

omit [Fintype I] [DecidableEq I] in
theorem Free.sum {ι : Type*} {i : I} {s : Finset ι} {p : ι → Poly I N}
    (hp : ∀ x ∈ s, Free i (p x)) : Free i (∑ x ∈ s, p x) := fun k => by
  rw [map_sum]
  exact Finset.sum_eq_zero fun x hx => hp x hx k

omit [Fintype I] [DecidableEq I] in
theorem free_C (i : I) (r : ℝ) : Free i (C r : Poly I N) := fun _ => pderiv_C

omit [Fintype I] in
theorem free_X {i j : I} (h : j ≠ i) (k : Fin N) : Free i (X (j, k) : Poly I N) := fun l => by
  rw [pderiv_X_ite]
  simp [h]

/-- The coupling of the spin at one site to a vector. -/
def link (i : I) (Q : Fin N → Poly I N) : Poly I N := ∑ k, X (i, k) * Q k

omit [Fintype I] in
theorem pderiv_link {i : I} {Q : Fin N → Poly I N} (hQ : ∀ k, Free i (Q k)) (c : Fin N) :
    pderiv (i, c) (link i Q) = Q c := by
  simp only [link, map_sum, Derivation.leibniz, hQ _ c, zero_add, pderiv_X_ite,
    smul_eq_mul, true_and, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

omit [Fintype I] in
theorem euler_link {i : I} {Q : Fin N → Poly I N} (hQ : ∀ k, Free i (Q k)) :
    euler i (link i Q) = link i Q := by
  simp only [euler, pderiv_link hQ]
  rfl

variable {i : I} {S₀ f : Poly I N} {Q : Fin N → Poly I N}

/-- The first moment of the spin at one site. -/
theorem total_axis (hS : Free i S₀) (hQ : ∀ k, Free i (Q k)) (hf : Free i f) (r : ℝ) :
    ((N : ℕ) - 1 : ℝ) * total (S₀ + C r * link i Q) (X (i, c) * f) =
      r * total (S₀ + C r * link i Q) (f * (Q c - X (i, c) * link i Q)) := by
  have h := total_stokes (S₀ + C r * link i Q) f i c
  have h1 (k : Fin N) : pderiv (i, k) (S₀ + C r * link i Q) = C r * Q k := by
    rw [map_add, hS k, zero_add, pderiv_C_mul, pderiv_link hQ]
  have h2 : euler i (S₀ + C r * link i Q) = C r * link i Q := by
    simp only [euler, h1]
    simp only [link, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h3 : f * (X (i, c) * euler i (S₀ + C r * link i Q) - pderiv (i, c) (S₀ + C r * link i Q)) =
      -(C r * (f * (Q c - X (i, c) * link i Q))) := by
    rw [h1, h2]
    ring
  rw [h3, hf.euler, hf c, mul_zero, total_neg, total_C_mul] at h
  have h0 : total (S₀ + C r * link i Q) 0 = 0 := by simp [total]
  rw [h0] at h
  linarith only [h]

/-- The difference of the second moments of the spin at one site. -/
theorem total_square (hS : Free i S₀) (hQ : ∀ k, Free i (Q k)) (hf : Free i f)
    (r : ℝ) : (N : ℝ) * total (S₀ + C r * link i Q) ((X (i, a) ^ 2 - X (i, b) ^ 2) * f) =
      r * total (S₀ + C r * link i Q) (f * (X (i, a) * Q a - X (i, b) * Q b -
        (X (i, a) ^ 2 - X (i, b) ^ 2) * link i Q)) := by
  let S := S₀ + C r * link i Q
  have h1 (k : Fin N) : pderiv (i, k) S = C r * Q k := by
    rw [map_add, hS k, zero_add, pderiv_C_mul, pderiv_link hQ]
  have h2 : euler i S = C r * link i Q := by
    simp only [euler, h1]
    simp only [link, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h (c : Fin N) : (N : ℝ) * total S (X (i, c) ^ 2 * f) - total S f =
      r * total S (f * (X (i, c) * Q c - X (i, c) ^ 2 * link i Q)) := by
    have h := total_stokes S (X (i, c) * f) i c
    have e1 (k : Fin N) : pderiv (i, k) (X (i, c) * f) = if c = k then f else 0 := by
      rw [Derivation.leibniz, hf k, pderiv_X_ite]
      by_cases hk : c = k <;> simp [hk]
    have e2 : euler i (X (i, c) * f) = X (i, c) * f := by
      simp only [euler, e1, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have e3 : X (i, c) * f * (X (i, c) * euler i S - pderiv (i, c) S) =
        -(C r * (f * (X (i, c) * Q c - X (i, c) ^ 2 * link i Q))) := by
      rw [h1, h2]
      ring
    rw [e3, e2, e1, ite_eq_left rfl, total_neg, total_C_mul,
      show X (i, c) * (X (i, c) * f) = X (i, c) ^ 2 * f by ring] at h
    linarith only [h]
  have ha := h a
  have hb := h b
  have e1 : (X (i, a) ^ 2 - X (i, b) ^ 2) * f = X (i, a) ^ 2 * f - X (i, b) ^ 2 * f := by ring
  have e2 : f * (X (i, a) * Q a - X (i, b) * Q b - (X (i, a) ^ 2 - X (i, b) ^ 2) * link i Q) =
      f * (X (i, a) * Q a - X (i, a) ^ 2 * link i Q) -
        f * (X (i, b) * Q b - X (i, b) ^ 2 * link i Q) := by ring
  change (N : ℝ) * total S _ = r * total S _
  rw [e1, e2, total_sub, total_sub]
  linarith only [ha, hb]

/-- The fourth moment of an uncoupled spin. -/
theorem total_square_link (hS : Free i S₀) (hQ : ∀ k, Free i (Q k)) :
    (N : ℝ) * (N + 2) * total S₀ ((X (i, a) ^ 2 - X (i, b) ^ 2) * link i Q ^ 2) =
      2 * total S₀ (Q a ^ 2 - Q b ^ 2) := by
  let L := link i Q
  have hz (p : Poly I N) (c : Fin N) : p * (X (i, c) * euler i S₀ - pderiv (i, c) S₀) = 0 := by
    rw [hS.euler, hS c, mul_zero, sub_zero, mul_zero]
  have h0 : total S₀ 0 = 0 := by simp [total]
  have hL (k : Fin N) : pderiv (i, k) L = Q k := pderiv_link hQ k
  have hE : euler i L = L := euler_link hQ
  have hmul (p q : Poly I N) : euler i (p * q) = p * euler i q + q * euler i p := by
    simp only [euler, Derivation.leibniz, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hX (c : Fin N) : euler i (X (i, c) : Poly I N) = X (i, c) := by
    simp only [euler, pderiv_X_ite, true_and, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  have h1 (c : Fin N) : (N + 2 : ℝ) * total S₀ (X (i, c) ^ 2 * L ^ 2) =
      total S₀ (L ^ 2) + 2 * total S₀ (X (i, c) * L * Q c) := by
    have h := total_stokes S₀ (X (i, c) * (L * L)) i c
    rw [hz, h0, hmul, hmul, hE, hX, Derivation.leibniz, Derivation.leibniz, hL, pderiv_X_ite,
      ite_eq_left ⟨rfl, rfl⟩,
      show X (i, c) * (X (i, c) * (L * L)) = X (i, c) ^ 2 * L ^ 2 by ring,
      show X (i, c) * (X (i, c) * (L * L + L * L) + L * L * X (i, c)) =
        C 3 * (X (i, c) ^ 2 * L ^ 2) by
          rw [show (C 3 : Poly I N) = 3 from map_ofNat C 3]; ring,
      show X (i, c) • (L • Q c + L • Q c) + (L * L) • (1 : Poly I N) =
        L ^ 2 + C 2 * (X (i, c) * L * Q c) by
          rw [show (C 2 : Poly I N) = 2 from map_ofNat C 2]
          simp only [smul_eq_mul]
          ring, total_add, total_C_mul, total_C_mul] at h
    linarith only [h]
  have h2 (c : Fin N) : (N : ℝ) * total S₀ (X (i, c) * L * Q c) = total S₀ (Q c ^ 2) := by
    have h := total_stokes S₀ (L * Q c) i c
    rw [hz, h0, hmul, hE, (hQ c).euler, Derivation.leibniz, hL, hQ c c, mul_zero, zero_add,
      smul_zero, zero_add, smul_eq_mul,
      show X (i, c) * (L * Q c) = X (i, c) * L * Q c by ring,
      show X (i, c) * (Q c * L) = X (i, c) * L * Q c by ring, ← sq] at h
    linarith only [h]
  have ha := h1 a
  have hb := h1 b
  have ha2 := h2 a
  have hb2 := h2 b
  rw [show (X (i, a) ^ 2 - X (i, b) ^ 2) * link i Q ^ 2 =
    X (i, a) ^ 2 * L ^ 2 - X (i, b) ^ 2 * L ^ 2 by ring, total_sub, total_sub]
  linear_combination (N : ℝ) * ha - (N : ℝ) * hb + 2 * ha2 - 2 * hb2


end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial
end
