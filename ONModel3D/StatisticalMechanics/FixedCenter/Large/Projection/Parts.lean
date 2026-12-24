module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection.Action
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection.Drift

/-! The two integrations by parts of center-kernel/projection.md, (6), before
conditioning on the visible coordinates. The second one subtracts the
rotations of the two hidden axes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection

open MeasureTheory MvPolynomial LeeYang

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {N : ℕ+} {a b : Fin N}
  {u v : E → I} {J : E → ℝ} {h : I → ℝ} {B : Poly I N} {w : I → Fin N → Poly I N}

/-- The weighted integral of a polynomial. -/
def total (S p : Poly I N) : ℝ := ∫ σ, ev p σ * Real.exp (ev S σ) ∂prior I N

omit [DecidableEq I] in
theorem total_add (S p q : Poly I N) : total S (p + q) = total S p + total S q := by
  simp only [total, ev_add, add_mul]
  exact integral_add (integrable_weight S (continuous_ev p)) (integrable_weight S (continuous_ev q))

omit [DecidableEq I] in
theorem total_neg (S p : Poly I N) : total S (-p) = -total S p := by
  simp only [total, ev_neg, neg_mul, integral_neg]

omit [DecidableEq I] in
theorem total_sub (S p q : Poly I N) : total S (p - q) = total S p - total S q := by
  rw [sub_eq_add_neg, total_add, total_neg, sub_eq_add_neg]

omit [DecidableEq I] in
theorem total_sum {ι : Type*} (S : Poly I N) (s : Finset ι) (p : ι → Poly I N) :
    total S (∑ k ∈ s, p k) = ∑ k ∈ s, total S (p k) := by
  simp only [total, ev_sum, Finset.sum_mul]
  exact integral_finsetSum _ fun k _ => integrable_weight S (continuous_ev _)

omit [DecidableEq I] in
theorem total_rot {k : Fin N} {c : Fin N} (hk : c ≠ k) (r : I → ℝ) (S p : Poly I N) :
    total S (rot c k r p + p * rot c k r S) = 0 := integral_rot_weight hk r S p

/-- The difference of the products of the two hidden coordinates. -/
def pairing (a b : Fin N) (i j : I) : Poly I N := X (i, a) * X (j, a) - X (i, b) * X (j, b)

omit [DecidableEq I] in
theorem total_sum_zero (S : Poly I N) (s : Finset (Fin N)) {p : I → Fin N → Poly I N}
    (hp : ∀ i, ∀ k ∈ s, total S (p i k) = 0) : total S (∑ i, ∑ k ∈ s, p i k) = 0 := by
  rw [total_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [total_sum]
  exact Finset.sum_eq_zero (hp i)

/-- The first integration by parts. -/
theorem total_first (hB : B ∈ visible I a b) {A : Poly I N} (hA : A ∈ visible I a b)
    (hw : ∀ i k, w i k ∈ visible I a b) :
    total (act a u v J h B) (A * (charge a b h w - ∑ i, X (i, a) * reduced a b u v J B w i)) =
      total (act a u v J h B) (∑ i, ∑ k ∈ outside a b, X (i, a) * (w i k * pderiv (i, k) A)) := by
  let S := act a u v J h B
  have hr (i : I) (k : Fin N) (hk : k ∈ outside a b) :
      total S (X (i, a) * (w i k * pderiv (i, k) A) +
        A * (X (i, a) * (pderiv (i, k) (w i k) + w i k * pderiv (i, k) S) -
          w i k * X (i, k) * pderiv (i, a) S)) = 0 := by
    have ha := (mem_outside.mp hk).1.symm
    rw [← total_rot ha (Pi.single i 1) S (A * w i k)]
    congr 1
    rw [Derivation.leibniz, rot_visible ha i (hA i).1, rot_visible ha i (hw i k i).1,
      rot_single ha i S, smul_eq_mul, smul_eq_mul]
    ring
  have hs := total_sum_zero S (outside a b) hr
  have hd (i : I) : pderiv (i, a) S = C (h i) * 1 + ∑ e, C (J e) *
      ((if u e = i then X (v e, a) else 0) + if v e = i then X (u e, a) else 0) := by
    rw [pderiv_act, ite_eq_left rfl, (hB i).1]
    ring
  have ha := sum_reduced (a := a) (b := b) u v J h B w (fun i => X (i, a)) 1
  simp only [← hd] at ha
  rw [one_mul] at ha
  have he : ∑ i, ∑ k ∈ outside a b, (X (i, a) * (w i k * pderiv (i, k) A) +
      A * (X (i, a) * (pderiv (i, k) (w i k) + w i k * pderiv (i, k) S) -
        w i k * X (i, k) * pderiv (i, a) S)) =
      ∑ i, ∑ k ∈ outside a b, X (i, a) * (w i k * pderiv (i, k) A) -
        A * (charge a b h w - ∑ i, X (i, a) * reduced a b u v J B w i) := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [ha]
    ring
  rw [he, total_sub] at hs
  linarith only [hs]

/-- The second integration by parts. -/
theorem total_second (hab : a ≠ b) (hB : B ∈ visible I a b) {A : Poly I N} (hA : A ∈ visible I a b)
    (hw : ∀ i k, w i k ∈ visible I a b) (j : I) :
    total (act a u v J h B)
        (A * (X (j, a) * charge a b h w - ∑ i, pairing a b i j * reduced a b u v J B w i)) =
      total (act a u v J h B)
        (∑ i, ∑ k ∈ outside a b, pairing a b i j * (w i k * pderiv (i, k) A)) := by
  let S := act a u v J h B
  have hr (i : I) (k : Fin N) (hk : k ∈ outside a b) :
      total S (pairing a b i j * (w i k * pderiv (i, k) A) +
        A * (pairing a b i j * (pderiv (i, k) (w i k) + w i k * pderiv (i, k) S) -
          w i k * X (i, k) * (X (j, a) * pderiv (i, a) S - X (j, b) * pderiv (i, b) S))) = 0 := by
    have ha := (mem_outside.mp hk).1.symm
    have hb := (mem_outside.mp hk).2.symm
    have h1 := total_rot ha (Pi.single i 1) S (X (j, a) * (A * w i k))
    have h2 := total_rot hb (Pi.single i 1) S (X (j, b) * (A * w i k))
    have h3 := total_sub S
      (rot a k (Pi.single i 1) (X (j, a) * (A * w i k)) +
        X (j, a) * (A * w i k) * rot a k (Pi.single i 1) S)
      (rot b k (Pi.single i 1) (X (j, b) * (A * w i k)) +
        X (j, b) * (A * w i k) * rot b k (Pi.single i 1) S)
    rw [h1, h2, sub_zero] at h3
    rw [← h3]
    congr 1
    simp only [Derivation.leibniz, rot_visible ha i (hA i).1, rot_visible ha i (hw i k i).1,
      rot_visible hb i (hA i).2, rot_visible hb i (hw i k i).2, rot_X_source ha, rot_X_source hb,
      rot_single ha i S, rot_single hb i S, smul_eq_mul, pairing]
    ring
  have hs := total_sum_zero S (outside a b) hr
  have hd (i : I) : X (j, a) * pderiv (i, a) S - X (j, b) * pderiv (i, b) S =
      C (h i) * X (j, a) + ∑ e, C (J e) * ((if u e = i then pairing a b (v e) j else 0) +
        if v e = i then pairing a b (u e) j else 0) := by
    rw [pderiv_act, pderiv_act, ite_eq_left rfl, ite_eq_right hab, (hB i).1, (hB i).2, add_zero,
      add_zero, add_zero, mul_add, Finset.mul_sum, Finset.mul_sum, add_sub_right_comm,
      ← Finset.sum_sub_distrib, add_comm, mul_comm (X (j, a))]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hu : u e = i <;> by_cases hv : v e = i <;> simp only [hu, hv, ite_true, ite_false,
      pairing] <;> ring
  have ha := sum_reduced (a := a) (b := b) u v J h B w (fun i => pairing a b i j) (X (j, a))
  simp only [← hd] at ha
  have he : ∑ i, ∑ k ∈ outside a b, (pairing a b i j * (w i k * pderiv (i, k) A) +
      A * (pairing a b i j * (pderiv (i, k) (w i k) + w i k * pderiv (i, k) S) -
        w i k * X (i, k) * (X (j, a) * pderiv (i, a) S - X (j, b) * pderiv (i, b) S))) =
      ∑ i, ∑ k ∈ outside a b, pairing a b i j * (w i k * pderiv (i, k) A) -
        A * (X (j, a) * charge a b h w - ∑ i, pairing a b i j * reduced a b u v J B w i) := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [ha]
    ring
  rw [he, total_sub] at hs
  linarith only [hs]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection
end
