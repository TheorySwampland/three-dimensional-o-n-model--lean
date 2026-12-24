module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection.Parts

/-! The square identity of center-kernel/projection.md, (7), and
center/transport.md, (2), before conditioning. The potential may couple
different sites, so its second derivative appears as a double sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection

open MvPolynomial LeeYang

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {N : ℕ+} {a b : Fin N}
  {u v : E → I} {J : E → ℝ} {h : I → ℝ} {B ψ : Poly I N} {w : I → Fin N → Poly I N}

omit [Fintype E] in
theorem pderiv_charge (w : I → Fin N → Poly I N) (i : I) {k : Fin N} (hk : k ∈ outside a b) :
    pderiv (i, k) (charge a b h w) =
      charge a b h (fun j l => pderiv (i, k) (w j l)) + C (h i) * w i k := by
  have h1 (j : I) (l : Fin N) : pderiv (i, k) (X (j, l) * w j l) =
      X (j, l) * pderiv (i, k) (w j l) + if j = i ∧ l = k then w j l else 0 := by
    rw [Derivation.leibniz, pderiv_X_ite, smul_eq_mul, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have h2 (j : I) : ∑ l ∈ outside a b, (if j = i ∧ l = k then w j l else 0) =
      if j = i then w i k else 0 := by
    by_cases hj : j = i
    · subst hj
      simp [hk]
    · simp [hj]
  simp only [charge, map_sum, pderiv_C_mul, h1, Finset.sum_add_distrib, h2, mul_add, mul_ite,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The edge contribution when the derivative falls on a coordinate. -/
def bondTerm (u v : E → I) (J : E → ℝ) (w : I → Fin N → Poly I N) (i j : I) (k : Fin N) :
    Poly I N :=
  ∑ e, C (J e) * ((if u e = j then (if v e = i then w (u e) k - w (v e) k else 0) else 0) +
    if v e = j then (if u e = i then w (v e) k - w (u e) k else 0) else 0)

omit [Fintype I] in
theorem pderiv_reduced (w : I → Fin N → Poly I N) (i j : I) {k : Fin N} (hk : k ∈ outside a b) :
    pderiv (i, k) (reduced a b u v J B w j) =
      reduced a b u v J B (fun j l => pderiv (i, k) (w j l)) j +
        ∑ l ∈ outside a b, w j l * pderiv (i, k) (pderiv (j, l) B) + bondTerm u v J w i j k := by
  have h1 (l : Fin N) : pderiv (i, k) (pderiv (j, l) (w j l) + w j l * pderiv (j, l) B) =
      (pderiv (j, l) (pderiv (i, k) (w j l)) + pderiv (i, k) (w j l) * pderiv (j, l) B) +
        w j l * pderiv (i, k) (pderiv (j, l) B) := by
    rw [map_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_comm (i, k) (j, l) (w j l)]
    ring
  have h2 (x y : I) : pderiv (i, k) (∑ l ∈ outside a b, (w x l - w y l) * X (y, l)) =
      ∑ l ∈ outside a b, (pderiv (i, k) (w x l) - pderiv (i, k) (w y l)) * X (y, l) +
        if y = i then w x k - w y k else 0 := by
    have h3 (l : Fin N) : pderiv (i, k) ((w x l - w y l) * X (y, l)) =
        (pderiv (i, k) (w x l) - pderiv (i, k) (w y l)) * X (y, l) +
          if y = i ∧ l = k then w x l - w y l else 0 := by
      rw [Derivation.leibniz, pderiv_X_ite, map_sub, smul_eq_mul, smul_eq_mul, mul_ite, mul_one,
        mul_zero]
      ring
    have h4 : ∑ l ∈ outside a b, (if y = i ∧ l = k then w x l - w y l else 0) =
        if y = i then w x k - w y k else 0 := by
      by_cases hy : y = i
      · simp [hy, hk]
      · simp [hy]
    simp only [map_sum, h3, Finset.sum_add_distrib, h4]
  have h5 (e : E) : pderiv (i, k) ((if u e = j then ∑ l ∈ outside a b,
        (w (u e) l - w (v e) l) * X (v e, l) else 0) + if v e = j then ∑ l ∈ outside a b,
          (w (v e) l - w (u e) l) * X (u e, l) else 0) =
      ((if u e = j then ∑ l ∈ outside a b, (pderiv (i, k) (w (u e) l) -
        pderiv (i, k) (w (v e) l)) * X (v e, l) else 0) + if v e = j then ∑ l ∈ outside a b,
          (pderiv (i, k) (w (v e) l) - pderiv (i, k) (w (u e) l)) * X (u e, l) else 0) +
      ((if u e = j then (if v e = i then w (u e) k - w (v e) k else 0) else 0) +
        if v e = j then (if u e = i then w (v e) k - w (u e) k else 0) else 0) := by
    by_cases hu : u e = j <;> by_cases hv : v e = j <;>
      simp only [hu, hv, ite_true, ite_false, map_add, map_zero, h2] <;> ring
  have h6 : ∑ e, pderiv (i, k) (C (J e) * ((if u e = j then ∑ l ∈ outside a b,
        (w (u e) l - w (v e) l) * X (v e, l) else 0) + if v e = j then ∑ l ∈ outside a b,
          (w (v e) l - w (u e) l) * X (u e, l) else 0)) =
      ∑ e, C (J e) * ((if u e = j then ∑ l ∈ outside a b, (pderiv (i, k) (w (u e) l) -
        pderiv (i, k) (w (v e) l)) * X (v e, l) else 0) + if v e = j then ∑ l ∈ outside a b,
          (pderiv (i, k) (w (v e) l) - pderiv (i, k) (w (u e) l)) * X (u e, l) else 0) +
        bondTerm u v J w i j k := by
    rw [bondTerm, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ => by rw [pderiv_C_mul, h5, mul_add]
  rw [reduced, map_add, map_sum, map_sum, h6, Finset.sum_congr rfl fun l _ => h1 l,
    Finset.sum_add_distrib, reduced]
  ring

/-- The terms with one hidden correlation in the square identity. -/
def remainder (a b : Fin N) (u v : E → I) (J : E → ℝ) (h : I → ℝ) (B ψ : Poly I N) : Poly I N :=
  ∑ i, ∑ k ∈ outside a b, X (i, a) * (C (h i) * pderiv (i, k) ψ ^ 2) +
    ∑ i, ∑ j, pairing a b i j * ∑ k ∈ outside a b, ∑ l ∈ outside a b,
      pderiv (i, k) (pderiv (j, l) ψ) ^ 2 +
    ∑ e, pairing a b (u e) (v e) * (C (J e) * ∑ k ∈ outside a b,
      (pderiv (u e, k) ψ - pderiv (v e, k) ψ) ^ 2) -
    ∑ i, ∑ j, pairing a b i j * ∑ k ∈ outside a b, ∑ l ∈ outside a b,
      pderiv (i, k) ψ * pderiv (j, l) ψ * pderiv (i, k) (pderiv (j, l) B)

omit [Fintype I] [DecidableEq I] in
theorem pairing_comm (i j : I) : pairing (N := N) a b i j = pairing a b j i := by
  rw [pairing, pairing, mul_comm (X (i, a)), mul_comm (X (i, b))]

omit [DecidableEq I] in
theorem charge_visible {w : I → Fin N → Poly I N} (hw : ∀ i k, w i k ∈ visible I a b) :
    charge a b h w ∈ visible I a b :=
  sum_mem fun i _ => mul_mem ((visible I a b).algebraMap_mem _) (sum_mem fun _ hk =>
    mul_mem (visible_X (mem_outside.mp hk).1 (mem_outside.mp hk).2 i) (hw i _))

omit [Fintype I] in
theorem reduced_visible (hB : B ∈ visible I a b) {w : I → Fin N → Poly I N}
    (hw : ∀ i k, w i k ∈ visible I a b) (j : I) : reduced a b u v J B w j ∈ visible I a b := by
  have hd (x y : I) : ∑ k ∈ outside a b, (w x k - w y k) * X (y, k) ∈ visible I a b :=
    sum_mem fun _ hk => mul_mem (sub_mem (hw x _) (hw y _))
      (visible_X (mem_outside.mp hk).1 (mem_outside.mp hk).2 y)
  refine add_mem (sum_mem fun k _ => add_mem (visible_pderiv (hw j k) _)
    (mul_mem (hw j k) (visible_pderiv hB _))) (sum_mem fun e _ =>
      mul_mem ((visible I a b).algebraMap_mem _) (add_mem ?_ ?_))
  · split_ifs
    · exact hd _ _
    · exact zero_mem _
  · split_ifs
    · exact hd _ _
    · exact zero_mem _

theorem sum_pick (s : Finset (Fin N)) (x y : I) (F : I → I → Fin N → Poly I N)
    (G : Fin N → Poly I N) :
    ∑ j, ∑ i, ∑ k ∈ s, F i j k * (if x = j then (if y = i then G k else 0) else 0) =
      ∑ k ∈ s, F y x k * G k := by
  rw [Finset.sum_eq_single x (fun j _ hj => by simp [hj.symm])
    (fun h => (h (Finset.mem_univ x)).elim), Finset.sum_eq_single y
      (fun i _ hi => by simp [hi.symm]) (fun h => (h (Finset.mem_univ y)).elim)]
  simp only [ite_true]

theorem sum_bondTerm (w : I → Fin N → Poly I N) :
    ∑ j, ∑ i, ∑ k ∈ outside a b, pairing a b i j * (w i k * bondTerm u v J w i j k) =
      -∑ e, pairing a b (u e) (v e) * (C (J e) * ∑ k ∈ outside a b, (w (u e) k - w (v e) k) ^ 2) := by
  have h (e : E) : ∑ j, ∑ i, ∑ k ∈ outside a b, pairing a b i j * (w i k * (C (J e) *
      ((if u e = j then (if v e = i then w (u e) k - w (v e) k else 0) else 0) +
        if v e = j then (if u e = i then w (v e) k - w (u e) k else 0) else 0))) =
      -(pairing a b (u e) (v e) * (C (J e) * ∑ k ∈ outside a b,
        (w (u e) k - w (v e) k) ^ 2)) := by
    have h1 := sum_pick (outside a b) (u e) (v e) (fun i j k => pairing a b i j * w i k * C (J e))
      (fun k => w (u e) k - w (v e) k)
    have h2 := sum_pick (outside a b) (v e) (u e) (fun i j k => pairing a b i j * w i k * C (J e))
      (fun k => w (v e) k - w (u e) k)
    have h3 (i j : I) (k : Fin N) (x y : Poly I N) : pairing a b i j * (w i k * (C (J e) * (x + y))) =
        pairing a b i j * w i k * C (J e) * x + pairing a b i j * w i k * C (J e) * y := by ring
    simp only [h3, Finset.sum_add_distrib]
    rw [h1, h2, pairing_comm (v e) (u e), Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [← Finset.sum_neg_distrib, ← Finset.sum_congr rfl fun e _ => h e]
  simp only [bondTerm, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun j _ => (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans
    Finset.sum_comm, Finset.sum_comm]

/-- The square identity for the unconditioned readings. -/
theorem total_square (hab : a ≠ b) (hB : B ∈ visible I a b) (hψ : ψ ∈ visible I a b) :
    total (act a u v J h B) (charge a b h (fun i k => pderiv (i, k) ψ) ^ 2 -
      2 * charge a b h (fun i k => pderiv (i, k) ψ) *
        ∑ i, X (i, a) * reduced a b u v J B (fun i k => pderiv (i, k) ψ) i +
      ∑ i, ∑ j, pairing a b i j * (reduced a b u v J B (fun i k => pderiv (i, k) ψ) i *
        reduced a b u v J B (fun i k => pderiv (i, k) ψ) j)) =
        total (act a u v J h B) (remainder a b u v J h B ψ) := by
  let S := act a u v J h B
  let w : I → Fin N → Poly I N := fun i k => pderiv (i, k) ψ
  let q := charge a b h w
  let g := reduced a b u v J B w
  let Q (i : I) (k : Fin N) := charge a b h (fun j l => pderiv (i, k) (w j l))
  let G (i : I) (k : Fin N) := reduced a b u v J B (fun j l => pderiv (i, k) (w j l))
  have hw (i : I) (k : Fin N) : w i k ∈ visible I a b := visible_pderiv hψ _
  have hq : q ∈ visible I a b := charge_visible hw
  have hg (j : I) : g j ∈ visible I a b := reduced_visible hB hw j
  have e1 := total_first (u := u) (v := v) (J := J) (h := h) hB hq hw
  have e2 (j : I) := total_second (u := u) (v := v) (J := J) (h := h) hab hB (hg j) hw j
  have e3 (i : I) (k : Fin N) := total_second (u := u) (v := v) (J := J) (h := h) hab hB (hw i k)
    (fun j l => visible_pderiv (hw j l) (i, k)) i
  let Y₁ := q * (q - ∑ i, X (i, a) * g i) -
    ∑ i, ∑ k ∈ outside a b, X (i, a) * (w i k * pderiv (i, k) q)
  let Y₂ (j : I) := g j * (X (j, a) * q - ∑ i, pairing a b i j * g i) -
    ∑ i, ∑ k ∈ outside a b, pairing a b i j * (w i k * pderiv (i, k) (g j))
  let Z (i : I) (k : Fin N) := w i k * (X (i, a) * Q i k - ∑ j, pairing a b j i * G i k j) -
    ∑ j, ∑ l ∈ outside a b, pairing a b j i * (pderiv (i, k) (w j l) * pderiv (j, l) (w i k))
  have hY₁ : total S Y₁ = 0 := by rw [total_sub, sub_eq_zero]; exact e1
  have hY₂ (j : I) : total S (Y₂ j) = 0 := by rw [total_sub, sub_eq_zero]; exact e2 j
  have hZ (i : I) (k : Fin N) : total S (Z i k) = 0 := by rw [total_sub, sub_eq_zero]; exact e3 i k
  have s1 : ∑ i, ∑ k ∈ outside a b, X (i, a) * (w i k * pderiv (i, k) q) =
      ∑ i, ∑ k ∈ outside a b, w i k * (X (i, a) * Q i k) +
        ∑ i, ∑ k ∈ outside a b, X (i, a) * (C (h i) * w i k ^ 2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [pderiv_charge w i hk]
    ring
  have s2 : ∑ j, ∑ i, ∑ k ∈ outside a b, pairing a b i j * (w i k * pderiv (i, k) (g j)) =
      ∑ j, ∑ i, ∑ k ∈ outside a b, w i k * (pairing a b j i * G i k j) +
        ∑ j, ∑ i, ∑ k ∈ outside a b, ∑ l ∈ outside a b, pairing a b i j *
          (w i k * w j l * pderiv (i, k) (pderiv (j, l) B)) +
        ∑ j, ∑ i, ∑ k ∈ outside a b, pairing a b i j * (w i k * bondTerm u v J w i j k) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun k hk => ?_
    rw [pderiv_reduced w i j hk, pairing_comm j i, mul_add, mul_add, mul_add, mul_add,
      Finset.mul_sum, Finset.mul_sum]
    have hs : ∑ l ∈ outside a b, pairing a b i j * (w i k * (w j l * pderiv (i, k)
        (pderiv (j, l) B))) = ∑ l ∈ outside a b, pairing a b i j * (w i k * w j l *
          pderiv (i, k) (pderiv (j, l) B)) := Finset.sum_congr rfl fun l _ => by ring
    rw [hs]
    ring
  have s3 : ∑ i, ∑ k ∈ outside a b, Z i k =
      ∑ i, ∑ k ∈ outside a b, w i k * (X (i, a) * Q i k) -
        ∑ j, ∑ i, ∑ k ∈ outside a b, w i k * (pairing a b j i * G i k j) -
        ∑ i, ∑ j, pairing a b i j * ∑ k ∈ outside a b, ∑ l ∈ outside a b,
          pderiv (i, k) (pderiv (j, l) ψ) ^ 2 := by
    have h1 : ∑ i, ∑ k ∈ outside a b, w i k * ∑ j, pairing a b j i * G i k j =
        ∑ j, ∑ i, ∑ k ∈ outside a b, w i k * (pairing a b j i * G i k j) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
    have h2 : ∑ i, ∑ k ∈ outside a b, ∑ j, ∑ l ∈ outside a b, pairing a b j i *
        (pderiv (i, k) (w j l) * pderiv (j, l) (w i k)) =
        ∑ i, ∑ j, pairing a b i j * ∑ k ∈ outside a b, ∑ l ∈ outside a b,
          pderiv (i, k) (pderiv (j, l) ψ) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [pairing_comm j i, pderiv_comm (j, l) (i, k) ψ, sq]
    simp only [Z, Finset.sum_sub_distrib, mul_sub]
    rw [h1, h2]
  have s4 : ∑ j, g j * (X (j, a) * q - ∑ i, pairing a b i j * g i) =
      q * ∑ i, X (i, a) * g i - ∑ i, ∑ j, pairing a b i j * (g i * g j) := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by ring
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have s5 : ∑ j, ∑ i, ∑ k ∈ outside a b, ∑ l ∈ outside a b, pairing a b i j *
      (w i k * w j l * pderiv (i, k) (pderiv (j, l) B)) =
      ∑ i, ∑ j, pairing a b i j * ∑ k ∈ outside a b, ∑ l ∈ outside a b,
        w i k * w j l * pderiv (i, k) (pderiv (j, l) B) := by
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  have s6 := sum_bondTerm (a := a) (b := b) (u := u) (v := v) (J := J) w
  have hp : q ^ 2 - 2 * q * ∑ i, X (i, a) * g i + ∑ i, ∑ j, pairing a b i j * (g i * g j) -
      remainder a b u v J h B ψ = Y₁ - ∑ j, Y₂ j + ∑ i, ∑ k ∈ outside a b, Z i k := by
    have hr : remainder a b u v J h B ψ =
        ∑ i, ∑ k ∈ outside a b, X (i, a) * (C (h i) * w i k ^ 2) +
        ∑ i, ∑ j, pairing a b i j * ∑ k ∈ outside a b, ∑ l ∈ outside a b,
          pderiv (i, k) (pderiv (j, l) ψ) ^ 2 +
        ∑ e, pairing a b (u e) (v e) * (C (J e) * ∑ k ∈ outside a b,
          (w (u e) k - w (v e) k) ^ 2) -
        ∑ i, ∑ j, pairing a b i j * ∑ k ∈ outside a b, ∑ l ∈ outside a b,
          w i k * w j l * pderiv (i, k) (pderiv (j, l) B) := rfl
    have hY : ∑ j, Y₂ j = ∑ j, g j * (X (j, a) * q - ∑ i, pairing a b i j * g i) -
        ∑ j, ∑ i, ∑ k ∈ outside a b, pairing a b i j * (w i k * pderiv (i, k) (g j)) :=
      Finset.sum_sub_distrib _ _
    rw [hY, s3, s4, s2, s5, s6, hr]
    simp only [Y₁]
    rw [s1]
    ring
  have ht : total S (q ^ 2 - 2 * q * ∑ i, X (i, a) * g i +
      ∑ i, ∑ j, pairing a b i j * (g i * g j) - remainder a b u v J h B ψ) = 0 := by
    rw [hp, total_add, total_sub, hY₁, total_sum, Finset.sum_eq_zero fun j _ => hY₂ j,
      total_sum_zero S _ fun i k _ => hZ i k, sub_zero, add_zero]
  rw [total_sub, sub_eq_zero] at ht
  exact ht

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection
end
