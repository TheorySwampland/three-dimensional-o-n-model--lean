module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle.Rule
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle.Worn

/-! One open chain between two labels of the same colour in the presence of diagonal
marks, insert/sample.md (2) in rooted form. The marks on the chain are read by its times,
the others stay in the model with the radii left. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle

open MeasureTheory Set
open Graph.Bridge
open MvPolynomial (X C pderiv)

variable {I E ι : Type} [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq ι] {N : ℕ+}
  {i j : Fin N} {u v : E → I} {J : E → ℝ} {q : I → ℝ}

/-- A diagonal tensor of one spin. -/
def mark (χ : Fin N → ℂ) (y : I) : Field I N := ∑ a, C (χ a) * X (y, a) ^ 2

/-- The product of the diagonal tensors with the weights `χ k` at the sites `x k`. -/
def marks (χ : ι → Fin N → ℂ) (x : ι → I) (S : Finset ι) : Field I N := ∏ k ∈ S, mark (χ k) (x k)

omit [Fintype I] in
theorem pderiv_mark (χ : Fin N → ℂ) (y w : I) (a : Fin N) :
    pderiv (w, a) (mark χ y) = C (if y = w then 2 * χ a else 0) * X (y, a) := by
  rw [mark, map_sum, Finset.sum_eq_single_of_mem a (Finset.mem_univ a) fun b _ hb => by
    rw [MvPolynomial.pderiv_C_mul, Derivation.leibniz_pow, MvPolynomial.pderiv_X_of_ne
      fun he => hb (congrArg Prod.snd he)]
    simp]
  rw [MvPolynomial.pderiv_C_mul, Derivation.leibniz_pow]
  by_cases h : y = w
  · subst h
    rw [MvPolynomial.pderiv_X_self, ite_eq_left rfl, map_mul, show (C 2 : Field I N) = 2 from rfl]
    simp only [Nat.add_one_sub_one, pow_one, smul_eq_mul, mul_one, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  · rw [MvPolynomial.pderiv_X_of_ne fun he => h (congrArg Prod.fst he), ite_eq_right h]
    simp

omit [Fintype I] in
theorem pderiv_marks (χ : ι → Fin N → ℂ) (x : ι → I) (S : Finset ι) (w : I) (a : Fin N) :
    pderiv (w, a) (marks χ x S) = ∑ k ∈ S, C (if x k = w then 2 * χ k a else 0) *
      (X (x k, a) * marks χ x (S.erase k)) := by
  induction S using Finset.induction_on with
  | empty => simp [marks]
  | insert k S hk ih =>
    have hs : marks χ x (insert k S) = mark (χ k) (x k) * marks χ x S := Finset.prod_insert hk
    rw [hs, Derivation.leibniz, ih, pderiv_mark, Finset.sum_insert hk, Finset.erase_insert hk,
      smul_eq_mul, smul_eq_mul, Finset.mul_sum, add_comm]
    refine congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun l hl => ?_)
    have hkl : k ∉ S.erase l := fun h => hk (Finset.mem_of_mem_erase h)
    have he : (insert k S).erase l = insert k (S.erase l) :=
      Finset.erase_insert_of_ne fun h => hk (h ▸ hl)
    rw [he, show marks χ x (insert k (S.erase l)) = mark (χ k) (x k) * marks χ x (S.erase l) from
      Finset.prod_insert hkl]
    ring

/-- The function of the remaining radii. -/
def rest (u v : E → I) {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e) (i j : Fin N) (F : Field I N) (q : I → ℝ) :
    (I → ℝ) → ℂ := left q (full u v hJ i j F)

omit [DecidableEq I] in
theorem rest_sum {A : Type*} (hJ : ∀ e, 0 ≤ J e) (S : Finset A) (c : A → ℂ) (F : A → Field I N)
    (T : I → ℝ) : rest u v hJ i j (∑ k ∈ S, C (c k) * F k) q T =
      ∑ k ∈ S, c k * rest u v hJ i j (F k) q T := by
  by_cases hT : T ∈ below q
  · simp only [rest, left, indicator_of_mem hT, full_sum, full_smul]
  · simp only [rest, left, indicator_of_notMem hT, mul_zero, Finset.sum_const_zero]

omit [DecidableEq I] in
/-- Times of a second chain add to those of the first one. -/
theorem rest_shift (hJ : ∀ e, 0 ≤ J e) (F : Field I N) (q T U : I → ℝ) :
    rest u v hJ i j F (q - T) U = rest u v hJ i j F q (T + U) := by
  have hm : U ∈ below (q - T) ↔ T + U ∈ below q := forall_congr' fun x => lt_sub_iff_add_lt'
  by_cases hU : U ∈ below (q - T)
  · simp only [rest, left, indicator_of_mem hU, indicator_of_mem (hm.mp hU), sub_sub]
  · simp only [rest, left, indicator_of_notMem hU, indicator_of_notMem (mt hm.mpr hU)]

omit [DecidableEq I] in
theorem rest_zero (hJ : ∀ e, 0 ≤ J e) (F : Field I N) {T U : I → ℝ} (hT : T ∉ below q)
    (hU : 0 ≤ U) : rest u v hJ i j F q (T + U) = 0 := by
  rw [rest, left, indicator_of_notMem fun h : T + U ∈ below q =>
    hT fun x => (le_add_of_nonneg_right (hU x)).trans_lt (h x)]

theorem rest_integrable (h : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hq : ∀ x, 0 < q x) (hQ : q ≤ 1)
    (y z : I) (F : Field I N) : Integrable (rest u v hJ i j F q) (link u v hJ y z) :=
  integrable_left h hJ hq hQ y z F

/-- The splitting at the first mark of the remaining mean. -/
theorem rest_first (h : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hq : ∀ x, 0 < q x) (hQ : q ≤ 1) (x : ι → I)
    {B : Finset ι} (hB : B.Nonempty) (y z : I) (F : Field I N) :
    (∀ k ∈ B, Integrable (fun p : (I → ℝ) × (I → ℝ) => rest u v hJ i j F q (p.1 + p.2))
      ((link u v hJ y (x k)).prod (worn u v hJ x (B.erase k) (x k) z))) ∧
    ∫ T, rest u v hJ i j F q T ∂worn u v hJ x B y z = ∑ k ∈ B, ∫ T, ∫ U,
      rest u v hJ i j F q (T + U) ∂worn u v hJ x (B.erase k) (x k) z ∂link u v hJ y (x k) :=
  worn_first hJ x hB y z (measurable_left (measurable_full hJ F) q)
    ((integrable_left h hJ hq hQ y z F).mono_measure (worn_le hJ x B y z))
    fun T hT => by
      rw [rest, left, indicator_of_notMem fun h' : T ∈ below q => hT fun w => (h' w).trans_le (hQ w)]

/-- The open chain between two labels of the colour `a`. -/
theorem chain_marks (h : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (χ : ι → Fin N → ℂ) (x : ι → I) (a : Fin N)
    (S : Finset ι) (hq : ∀ x, 0 < q x) (hQ : q ≤ 1) (y z : I) :
    full u v hJ i j (X (y, a) * (X (z, a) * marks χ x S)) q =
      1 / 2 * ∑ B ∈ S.powerset, (∏ k ∈ B, χ k a) *
        ∫ T, rest u v hJ i j (marks χ x (S \ B)) q T ∂worn u v hJ x B y z := by
  induction S using Finset.strongInductionOn generalizing q y z with
  | _ S ih =>
    let G (k : ι) : Field I N := X (x k, a) * (X (z, a) * marks χ x (S.erase k))
    have hd (w : I) : pderiv (w, a) (X (z, a) * marks χ x S) =
        ∑ o ∈ Finset.insertNone S, C (Option.elim o (if z = w then 1 else 0)
          fun k => if x k = w then 2 * χ k a else 0) * Option.elim o (marks χ x S) G := by
      rw [Finset.sum_insertNone, Derivation.leibniz, pderiv_marks, smul_eq_mul, smul_eq_mul,
        Finset.mul_sum, add_comm]
      refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun k _ => ?_)
      · by_cases hz : z = w
        · subst hz
          rw [MvPolynomial.pderiv_X_self]
          simp
        · rw [MvPolynomial.pderiv_X_of_ne fun he => hz (congrArg Prod.fst he)]
          simp [hz]
      · simp only [Option.elim_some, G]
        ring
    have hstart : full u v hJ i j (X (y, a) * (X (z, a) * marks χ x S)) q =
        1 / 2 * (∫ T, rest u v hJ i j (marks χ x S) q T ∂link u v hJ y z +
          ∑ k ∈ S, 2 * χ k a * ∫ T, rest u v hJ i j (G k) q T ∂link u v hJ y (x k)) := by
      rw [pull_label h hJ hq hQ]
      refine congrArg _ ?_
      have hw (w : I) : ∫ T, left q (full u v hJ i j (pderiv (w, a) (X (z, a) * marks χ x S))) T
          ∂link u v hJ y w = (if z = w then 1 else 0) *
            ∫ T, rest u v hJ i j (marks χ x S) q T ∂link u v hJ y w +
          ∑ k ∈ S, (if x k = w then 2 * χ k a else 0) *
            ∫ T, rest u v hJ i j (G k) q T ∂link u v hJ y w := by
        rw [hd]
        change ∫ T, rest u v hJ i j _ q T ∂_ = _
        simp only [rest_sum]
        rw [integral_finsetSum _ fun o _ => (rest_integrable h hJ hq hQ y w _).const_mul _,
          Finset.sum_insertNone]
        simp only [integral_const_mul, Option.elim_none, Option.elim_some]
      simp only [hw, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ z), Finset.sum_comm]
      refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ (x k))]
    let K (k : ι) (B : Finset ι) : ℂ := χ k a * (∏ l ∈ B, χ l a) * ∫ T, ∫ U,
      rest u v hJ i j (marks χ x (S.erase k \ B)) q (T + U) ∂worn u v hJ x B (x k) z
        ∂link u v hJ y (x k)
    have hset {k : ι} {B : Finset ι} (hk : k ∈ B) : S.erase k \ B.erase k = S \ B := by
      ext l
      simp only [Finset.mem_sdiff, Finset.mem_erase]
      exact ⟨fun h => ⟨h.1.2, fun h' => h.2 ⟨h.1.1, h'⟩⟩,
        fun h => ⟨⟨fun he => h.2 (he ▸ hk), h.1⟩, fun h' => h.2 h'.2⟩⟩
    have hnext (k : ι) (hk : k ∈ S) : 2 * χ k a * ∫ T, rest u v hJ i j (G k) q T
        ∂link u v hJ y (x k) = ∑ B ∈ (S.erase k).powerset, K k B := by
      have h1 : ∀ᵐ T ∂link u v hJ y (x k), rest u v hJ i j (G k) q T =
          ∑ B ∈ (S.erase k).powerset, 1 / 2 * (∏ l ∈ B, χ l a) * ∫ U,
            rest u v hJ i j (marks χ x (S.erase k \ B)) q (T + U) ∂worn u v hJ x B (x k) z := by
        filter_upwards [link_nonneg (u := u) (v := v) hJ y (x k)] with T hT
        by_cases hb : T ∈ below q
        · have h2 := ih _ (Finset.erase_ssubset hk) (q := q - T) (left_pos hb)
            ((sub_le_self _ hT).trans hQ) (x k) z
          rw [show rest u v hJ i j (G k) q T = full u v hJ i j (G k) (q - T) by
            rw [rest, left, indicator_of_mem hb], h2, Finset.mul_sum]
          refine Finset.sum_congr rfl fun B _ => ?_
          simp only [rest_shift hJ, mul_assoc]
        · rw [show rest u v hJ i j (G k) q T = 0 by
            rw [rest, left, indicator_of_notMem hb]]
          refine (Finset.sum_eq_zero fun B _ => ?_).symm
          rw [integral_eq_zero_of_ae, mul_zero]
          filter_upwards [worn_nonneg (u := u) (v := v) hJ x B (x k) z] with U hU
          exact rest_zero hJ _ hb hU
      have hi (B : Finset ι) (hB : B ∈ (S.erase k).powerset) : Integrable (fun T => ∫ U,
          rest u v hJ i j (marks χ x (S.erase k \ B)) q (T + U) ∂worn u v hJ x B (x k) z)
            (link u v hJ y (x k)) := by
        have hkB : k ∉ B := fun h' => Finset.notMem_erase k S (Finset.mem_powerset.mp hB h')
        have h3 := (rest_first (u := u) (v := v) h hJ hq hQ x (Finset.insert_nonempty k B) y z
          (marks χ x (S.erase k \ B))).1 k (Finset.mem_insert_self k B)
        rw [Finset.erase_insert hkB] at h3
        exact h3.integral_prod_left
      rw [integral_congr_ae h1, integral_finsetSum _ fun B hB => (hi B hB).const_mul _,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun B _ => ?_
      rw [integral_const_mul]
      simp only [K]
      ring
    rw [hstart, Finset.sum_congr rfl hnext, ← sum_first,
      ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset S)]
    refine congrArg _ (congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun B hB => ?_))
    · rw [Finset.prod_empty, one_mul, Finset.sdiff_empty, worn_empty]
    · rw [(rest_first (u := u) (v := v) h hJ hq hQ x (Finset.ne_empty_iff_nonempty.mp
        (Finset.ne_of_mem_erase hB)) y z _).2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [K]
      rw [hset hk, Finset.mul_prod_erase B (fun l => χ l a) hk]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle
end
