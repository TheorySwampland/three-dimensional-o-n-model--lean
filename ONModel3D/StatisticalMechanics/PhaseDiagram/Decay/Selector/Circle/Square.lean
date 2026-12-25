module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle.Remove

/-! Two labels at one site in the presence of other labels: they are joined to each other or
to two of the others, with nonnegative masses which do not depend on their colours. So the
square of the coordinate `i` is bounded by a constant and by the double label of a null
direction, which has the smaller unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle

open MeasureTheory Set Function
open Graph.Bridge
open MvPolynomial (C pderiv)

variable {I E κ : Type} [Fintype I] [Fintype E] [DecidableEq I] [Fintype κ] [LinearOrder κ]
  {N : ℕ+} {i j : Fin N} {u v : E → I} {J : E → ℝ} {q : I → ℝ}

/-- The mean of labels with nonnegative products, at all radii. -/
def bare (u v : E → I) {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e) (i j : Fin N) (r : κ → κ → ℝ) (x : κ → I)
    (s : Finset κ) (q : I → ℝ) : ℝ :=
  ∑ σ ∈ matchings s, edgeProd (fun k l => r k l / 2) σ * bond u v hJ i j x s σ q

theorem full_bare (h : i ≠ j) (hJ : ∀ e, 0 ≤ J e) {r : κ → κ → ℝ} {w : κ → Fin N → ℂ}
    (hw : ∀ k l, w k ⬝ᵥ w l = (r k l : ℂ)) (x : κ → I) (s : Finset κ) (hq : ∀ x, 0 < q x)
    (hQ : q ≤ 1) : full u v hJ i j (legs w x s) q = (bare u v hJ i j r x s q : ℂ) := by
  rw [(wick_bound h hJ x s hq hQ).2 w, bare, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Complex.ofReal_mul]
  refine congrArg (· * _) ?_
  simp only [edgeProd, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [half, hw]
  push_cast
  ring

theorem bare_nonneg (h : i ≠ j) (hJ : ∀ e, 0 ≤ J e) {r : κ → κ → ℝ} (hr : ∀ k l, 0 ≤ r k l)
    (x : κ → I) (s : Finset κ) (hq : ∀ x, 0 < q x) (hQ : q ≤ 1) : 0 ≤ bare u v hJ i j r x s q :=
  Finset.sum_nonneg fun σ hσ => mul_nonneg
    (Finset.prod_nonneg fun _ _ => div_nonneg (hr _ _) zero_le_two)
      ((wick_bound (u := u) (v := v) h hJ x s hq hQ).1 σ hσ).1

/-- One label in front of others, at all radii. -/
theorem full_front (h : i ≠ j) (hJ : ∀ e, 0 ≤ J e) {r : κ → κ → ℝ} (hr : ∀ k l, 0 ≤ r k l)
    {w : κ → Fin N → ℂ} (hw : ∀ k l, w k ⬝ᵥ w l = (r k l : ℂ)) (x : κ → I) (s : Finset κ) (y : I) :
    ∃ B : κ → (I → ℝ) → ℝ, (∀ l, Measurable (B l)) ∧ ∀ q : I → ℝ, (∀ x, 0 < q x) → q ≤ 1 →
      (∀ l ∈ s, 0 ≤ B l q) ∧ ∀ c : Fin N → ℂ, full u v hJ i j (leg c y * legs w x s) q =
        ∑ l ∈ s, (c ⬝ᵥ w l) * (B l q : ℂ) := by
  have hm (l : κ) : Measurable (bare u v hJ i j r x (s.erase l)) :=
    Finset.measurable_fun_sum _ fun σ _ => (measurable_bond hJ x _ σ).const_mul _
  have hb (l : κ) (q : I → ℝ) (hq : ∀ x, 0 < q x) (hQ : q ≤ 1) :
      0 ≤ bare u v hJ i j r x (s.erase l) q ∧ bare u v hJ i j r x (s.erase l) q ≤
        ‖full u v hJ i j (legs w x (s.erase l)) q‖ := by
    have h1 := bare_nonneg (u := u) (v := v) h hJ hr x (s.erase l) hq hQ
    rw [full_bare h hJ hw x _ hq hQ, Complex.norm_real]
    exact ⟨h1, le_abs_self _⟩
  have hs (l : κ) (q : I → ℝ) (hq : ∀ x, 0 < q x) (hQ : q ≤ 1) := left_spread (A := Unit)
    (P := Finset.univ) (t := fun _ => bare u v hJ i j r x (s.erase l)) h hJ hq hQ y (x l)
    (fun _ _ => hm l) (F₁ := legs w x (s.erase l)) fun q hq hQ _ _ => hb l q hq hQ
  refine ⟨fun l q => 1 / 2 * ∫ T, left q (bare u v hJ i j r x (s.erase l)) T ∂link u v hJ y (x l),
    fun l => (measurable_rest hJ (hm l) _ _).const_mul _, fun q hq hQ => ⟨fun l _ =>
      mul_nonneg (by norm_num) ((hs l q hq hQ).1 () (Finset.mem_univ _)), fun c => ?_⟩⟩
  rw [pull_leg h hJ hq hQ]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [(hs l q hq hQ).2 _ (fun _ => 1) fun q hq hQ => by
    rw [full_bare h hJ hw x _ hq hQ]
    simp]
  simp only [Finset.univ_unique, Finset.sum_singleton, one_mul]
  push_cast
  ring

/-- Two labels at one site. -/
theorem square_split (h : i ≠ j) (hJ : ∀ e, 0 ≤ J e) {r : κ → κ → ℝ} (hr : ∀ k l, 0 ≤ r k l)
    {w : κ → Fin N → ℂ} (hw : ∀ k l, w k ⬝ᵥ w l = (r k l : ℂ))
    (he : ∀ k, (Pi.single i 1 : Fin N → ℂ) ⬝ᵥ w k = 1) (x : κ → I) (s : Finset κ) (y : I) :
    ∃ (A : ℝ) (B : κ → κ → ℝ), 0 ≤ A ∧ (∀ k ∈ s, ∀ l ∈ s.erase k, 0 ≤ B k l) ∧
      ∀ c c' : Fin N → ℂ, mom u v J (leg c y * (leg c' y * legs w x s)) 1 =
        (c ⬝ᵥ c') * A + ∑ k ∈ s, ∑ l ∈ s.erase k, (c ⬝ᵥ w k) * (c' ⬝ᵥ w l) * B k l := by
  have hp : ∀ x : I, (0 : ℝ) < (1 : I → ℝ) x := fun _ => one_pos
  set Z := (vacancy (graph u v J hJ) i j 1).toReal with hZ
  have hz : (Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (empty_pos h hJ).ne'
  have hZ0 : 0 ≤ Z := ENNReal.toReal_nonneg
  choose B hBm hB using fun k => full_front (u := u) (v := v) h hJ hr hw x (s.erase k) y
  have h0 := left_spread (A := Unit) (P := Finset.univ) (t := fun _ => bare u v hJ i j r x s) h hJ hp
    le_rfl y y (fun _ _ => Finset.measurable_fun_sum _ fun σ _ => (measurable_bond hJ x _ σ).const_mul _)
    (F₁ := legs w x s) fun q hq hQ _ _ => by
      rw [full_bare h hJ hw x _ hq hQ, Complex.norm_real]
      exact ⟨bare_nonneg h hJ hr x s hq hQ, le_abs_self _⟩
  have h1 (k : κ) := left_spread (u := u) (v := v) (P := s.erase k) (t := fun l => B k l) h hJ hp
    le_rfl y (x k) (fun l _ => hBm k l)
    (F₁ := leg (Pi.single i 1) y * legs w x (s.erase k)) fun q hq hQ l hl => by
      have h2 := (hB k q hq hQ).2 (Pi.single i 1)
      simp only [he, one_mul] at h2
      refine ⟨(hB k q hq hQ).1 l hl, ?_⟩
      rw [h2, ← Complex.ofReal_sum, Complex.norm_real]
      exact (Finset.single_le_sum (fun l hl => (hB k q hq hQ).1 l hl) hl).trans (le_abs_self _)
  refine ⟨1 / 2 * (∫ T, left 1 (bare u v hJ i j r x s) T ∂link u v hJ y y) / Z,
    fun k l => 1 / 2 * (∫ T, left 1 (B k l) T ∂link u v hJ y (x k)) / Z,
    div_nonneg (mul_nonneg (by norm_num) (h0.1 () (Finset.mem_univ _))) hZ0,
    fun k _ l hl => div_nonneg (mul_nonneg (by norm_num) ((h1 k).1 l hl)) hZ0, fun c c' => ?_⟩
  have h2 := pull_slope (u := u) (v := v) h hJ hp le_rfl c y (leg c' y * legs w x s)
    (Finset.insertNone s) (fun o => o.elim y x) (fun o => o.elim c' w)
    (fun o => o.elim (legs w x s) fun k => leg c' y * legs w x (s.erase k)) fun t a => by
      rw [Finset.sum_insertNone, Derivation.leibniz, pderiv_legs, pderiv_leg, smul_eq_mul,
        smul_eq_mul, Finset.mul_sum, add_comm]
      refine congrArg₂ (· + ·) (mul_comm _ _) (Finset.sum_congr rfl fun k _ => ?_)
      change leg c' y * (C (if x k = t then w k a else 0) * legs w x (s.erase k)) =
        C (if x k = t then w k a else 0) * (leg c' y * legs w x (s.erase k))
      ring
  have h3 : ∫ T, left 1 (full u v hJ i j (legs w x s)) T ∂link u v hJ y y =
      ((∫ T, left 1 (bare u v hJ i j r x s) T ∂link u v hJ y y : ℝ) : ℂ) := by
    rw [h0.2 _ (fun _ => 1) fun q hq hQ => by
      rw [full_bare h hJ hw x _ hq hQ]
      simp]
    simp
  have h4 (k : κ) := (h1 k).2 (leg c' y * legs w x (s.erase k)) (fun l => c' ⬝ᵥ w l)
    fun q hq hQ => (hB k q hq hQ).2 c'
  rw [Finset.sum_insertNone, full] at h2
  refine mul_left_cancel₀ hz (h2.trans ?_)
  simp only [Option.elim_none, Option.elim_some, h3, h4]
  rw [mul_add, Finset.mul_sum]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun k _ => ?_)
  · push_cast
    field_simp
  · rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    push_cast
    field_simp

/-- The square of the coordinate `i` against the constant and a null direction `g`. -/
theorem square_le (h : i ≠ j) (hJ : ∀ e, 0 ≤ J e) {f : κ → Fin N → ℝ} {g : Fin N → ℝ}
    (hf : ∀ k, ∑ a ∈ Finset.univ.erase i, f k a ^ 2 ≤ 1)
    (hg : ∑ a ∈ Finset.univ.erase i, g a ^ 2 = 1) {c : ℝ} (hc : 0 < c)
    (hcf : ∀ k, c ≤ skew i g (f k)) (x : κ → I) (s : Finset κ) (y : I) :
    (mom u v J (leg (null i 0) y * (leg (null i 0) y * legs (fun k => null i (f k)) x s)) 1).re ≤
      (mom u v J (legs (fun k => null i (f k)) x s) 1).re + (c ^ 2)⁻¹ *
        (mom u v J (leg (null i g) y * (leg (null i g) y * legs (fun k => null i (f k)) x s)) 1).re := by
  have h0 : null i (0 : Fin N → ℝ) = Pi.single i 1 := by
    funext a
    by_cases ha : a = i
    · simp [null, ha]
    · simp [null, ha]
  have he (k : κ) : (Pi.single i 1 : Fin N → ℂ) ⬝ᵥ null i (f k) = 1 := by
    simp [single_dotProduct, null]
  have hr (k l : κ) := (skew_bounds (hf k) (hf l)).1
  obtain ⟨A, B, hA, hB, hQ⟩ := square_split (u := u) (v := v) h hJ
    (r := fun k l => skew i (f k) (f l)) hr (fun k l => null_dot i (f k) (f l)) he x s y
  have h1 : (mom u v J (leg (null i 0) y * (leg (null i 0) y * legs (fun k => null i (f k)) x s))
      1).re = A + ∑ k ∈ s, ∑ l ∈ s.erase k, B k l := by
    rw [hQ, h0]
    simp only [he, one_mul, single_dotProduct, Pi.single_eq_same]
    norm_cast
  have h2 : (mom u v J (leg (null i g) y * (leg (null i g) y * legs (fun k => null i (f k)) x s))
      1).re = ∑ k ∈ s, ∑ l ∈ s.erase k, skew i g (f k) * skew i g (f l) * B k l := by
    rw [hQ]
    have h3 : skew i g g = 0 := by
      rw [skew, sub_eq_zero, ← hg]
      exact Finset.sum_congr rfl fun a _ => sq _
    simp only [null_dot, h3, Complex.ofReal_zero, zero_mul, zero_add]
    norm_cast
  have h4 : A ≤ (mom u v J (legs (fun k => null i (f k)) x s) 1).re := by
    have h5 (a : Fin N) : mom u v J (leg (Pi.single a 1) y ^ 2 *
        legs (fun k => null i (f k)) x s) 1 =
          mom u v J (leg (Pi.single a 1) y * (leg (Pi.single a 1) y *
            legs (fun k => null i (f k)) x s)) 1 := by
      rw [sq, mul_assoc]
    rw [mom_colours _ y]
    simp only [h5, hQ, single_dotProduct, one_mul, Pi.single_eq_same]
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    have h6 : ∑ k ∈ s, ∑ a : Fin N, ∑ l ∈ s.erase k, null i (f k) a * null i (f l) a * (B k l : ℂ) =
        ((∑ k ∈ s, ∑ l ∈ s.erase k, skew i (f k) (f l) * B k l : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← Finset.sum_mul, ← null_dot, dotProduct]
    rw [h6, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Complex.add_re,
      Complex.ofReal_re, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
    have h7 : 0 ≤ ∑ k ∈ s, ∑ l ∈ s.erase k, skew i (f k) (f l) * B k l :=
      Finset.sum_nonneg fun k hk => Finset.sum_nonneg fun l hl => mul_nonneg (hr k l) (hB k hk l hl)
    have h8 : A ≤ (N.val : ℝ) * A := le_mul_of_one_le_left hA (by exact_mod_cast N.pos)
    linarith
  rw [h1, h2]
  have h7 : ∑ k ∈ s, ∑ l ∈ s.erase k, B k l ≤ (c ^ 2)⁻¹ *
      ∑ k ∈ s, ∑ l ∈ s.erase k, skew i g (f k) * skew i g (f l) * B k l := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l hl => ?_
    rw [← mul_assoc]
    refine le_mul_of_one_le_left (hB k hk l hl) ?_
    rw [← div_eq_inv_mul, one_le_div (by positivity), sq]
    exact mul_le_mul (hcf k) (hcf l) hc.le (hc.le.trans (hcf k))
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle
end
