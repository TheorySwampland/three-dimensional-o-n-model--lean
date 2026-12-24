module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial.Band

/-! A square integrable reading of the lengths which is orthogonal to the range of
the drift is constant, center-kernel/projection.md, lines 176–200. The cutoff
in the degree and the double commutator replace elliptic regularity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial

open MeasureTheory MvPolynomial Finset Filter
open scoped InnerProductSpace Topology

variable {P : Type} [Fintype P] [DecidableEq P] {n : ℕ} {R r B : ℝ}
  {c : P → ℕ → MvPolynomial P ℝ} {g : P → C(P → ℝ, ℝ)}

/-- The bands of the drift have summable size. -/
theorem summable_drop (hR : 0 < R) (hc : Bands R r B c g) (ψ : MvPolynomial P ℝ) :
    Summable fun D => trace n R (drop n R c D ψ) := by
  let l := ψ.totalDegree
  have hr := hc.size_nonneg
  have hB := hc.rate_nonneg
  have h1 (D : ℕ) : ‖trace n R (drop n R c D ψ)‖ ≤
      price P n R r B D * (1 + ((D * 1 : ℕ) : ℝ)) ^ 5 * ((l + 1) * l * ‖trace n R ψ‖) := by
    let v := drop n R c D ψ
    have hp := price_nonneg (P := P) (n := n) (R := R) hr hB D
    have h2 : ‖trace n R v‖ ^ 2 ≤ price P n R r B D * (((l + D : ℕ) : ℝ) * l) *
        (‖trace n R v‖ * ‖trace n R ψ‖) := by
      rw [← real_inner_self_eq_norm_sq, inner_drop hR]
      exact (le_abs_self _).trans (abs_band_le hR hc D (totalDegree_drop hc D le_rfl) le_rfl)
    have h3 : ‖trace n R v‖ ≤ price P n R r B D * (((l + D : ℕ) : ℝ) * l) * ‖trace n R ψ‖ := by
      rcases (norm_nonneg (trace n R v)).eq_or_lt with h | h
      · rw [← h]
        positivity
      · refine le_of_mul_le_mul_left ?_ h
        calc _ = ‖trace n R v‖ ^ 2 := (sq _).symm
          _ ≤ _ := h2
          _ = _ := by ring
    refine h3.trans ?_
    have h4 : ((l + D : ℕ) : ℝ) ≤ (1 + ((D * 1 : ℕ) : ℝ)) ^ 5 * (l + 1) := by
      have e1 : (1 : ℝ) + D ≤ (1 + D) ^ 5 := le_self_pow₀ (by linarith only [Nat.cast_nonneg (α := ℝ) D])
        (by norm_num)
      push_cast
      rw [mul_one]
      have e2 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
      have e3 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
      nlinarith only [e1, e2, e3, mul_le_mul_of_nonneg_right e1 (add_nonneg e3 zero_le_one),
        mul_nonneg e2 e3]
    calc price P n R r B D * (((l + D : ℕ) : ℝ) * l) * ‖trace n R ψ‖ ≤
          price P n R r B D * ((1 + ((D * 1 : ℕ) : ℝ)) ^ 5 * (l + 1) * l) * ‖trace n R ψ‖ := by
          gcongr
      _ = _ := by ring
  exact Summable.of_norm_bounded ((summable_price hr hB).mul_right _) h1

/-- The sum of all bands represents the drift. -/
theorem hasSum_drop (hR : 0 < R) (hc : Bands R r B c g) (ψ : MvPolynomial P ℝ) {w : Room P n R}
    (hw : ∀ φ, ⟪trace n R φ, w⟫_ℝ = form n R g φ ψ) :
    HasSum (fun D => trace n R (drop n R c D ψ)) w := by
  have hs := (summable_drop (n := n) hR hc ψ).hasSum
  have he : ∑' D, trace n R (drop n R c D ψ) = w := by
    refine sub_eq_zero.mp (eq_zero_of_inner_val fun φ => ?_)
    have h1 := (innerSL ℝ (trace n R φ)).hasSum hs
    have h2 : HasSum (fun D => band n R c D φ ψ)
        ⟪trace n R φ, ∑' D, trace n R (drop n R c D ψ)⟫_ℝ :=
      h1.congr_fun fun D => (inner_drop hR D φ ψ).symm
    have h3 := h2.unique (hasSum_band hc φ ψ)
    rw [real_inner_comm, inner_sub_right]
    change ⟪trace n R φ, _⟫_ℝ - ⟪trace n R φ, w⟫_ℝ = 0
    rw [h3, hw, sub_self]
  rwa [he] at hs

/-- The smooth cutoff of the components. -/
def smooth (φ : ℕ → MvPolynomial P ℝ) (m : ℕ) : MvPolynomial P ℝ :=
  ∑ k ∈ range (2 * m), Projection.cutoff m k • φ k

theorem band_smooth (hR : 0 < R) (D : ℕ) (φ : ℕ → MvPolynomial P ℝ) (m : ℕ) :
    band n R c D (smooth φ m) (smooth φ m) = ∑ k ∈ range (2 * m), ∑ l ∈ range (2 * m),
      Projection.cutoff m k * Projection.cutoff m l * band n R c D (φ k) (φ l) := by
  have h1 (ψ : MvPolynomial P ℝ) : band n R c D (smooth φ m) ψ =
      ∑ k ∈ range (2 * m), Projection.cutoff m k * band n R c D (φ k) ψ := by
    rw [← inner_drop hR, smooth, map_sum, sum_inner]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, real_inner_smul_left, inner_drop hR]
  rw [h1]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [band_comm, h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [band_comm D (φ l), mul_assoc]

/-- Cutoffs of a reading orthogonal to the drift have vanishing form. -/
theorem exists_smooth (hR : 0 < R) (hc : Bands R r B c g) {y : Room P n R}
    {w : MvPolynomial P ℝ → Room P n R}
    (hw : ∀ φ ψ, ⟪trace n R φ, w ψ⟫_ℝ = form n R g φ ψ) (h0 : ∀ ψ, ⟪y, w ψ⟫_ℝ = 0) :
    ∃ A : ℕ → MvPolynomial P ℝ, Tendsto (fun m => form n R g (A m) (A m)) atTop (𝓝 0) ∧
      ∀ q : MvPolynomial P ℝ, ∀ᶠ m in atTop, ⟪trace n R (A m), trace n R q⟫_ℝ = ⟪y, trace n R q⟫_ℝ := by
  obtain ⟨φ, hd, hs, hq, hz⟩ := exists_component y
  have ht := Projection.tendsto_cutoff (d := 1) (c := price P n R r B)
    (a := fun k => ‖trace n R (φ k)‖) (B := fun D k l => band n R c D (φ k) (φ l))
    (price_nonneg hc.size_nonneg hc.rate_nonneg) (fun k => norm_nonneg _)
    (fun D k l => band_comm D _ _)
    (fun D k l => abs_band_le hR hc D (hd k) (hd l))
    (fun D k l hk => by
      rw [mul_one] at hk
      rw [← inner_drop hR]
      exact hz _ k hk _ (totalDegree_drop hc D (hd l)))
    (fun l => by
      have h := (innerSL ℝ y).hasSum (hasSum_drop hR hc (φ l) fun φ' => hw φ' (φ l))
      change HasSum _ ⟪y, w (φ l)⟫_ℝ at h
      rw [h0] at h
      refine h.congr_fun fun D => ?_
      change _ = ⟪y, trace n R (drop n R c D (φ l))⟫_ℝ
      rw [mul_one, ← hq _ _ (totalDegree_drop hc D (hd l))]
      exact Finset.sum_congr rfl fun k _ => (inner_drop hR D (φ k) _).symm)
    hs (summable_price hc.size_nonneg hc.rate_nonneg)
  refine ⟨smooth φ, ht.congr fun m => ?_, fun q => ?_⟩
  · simp only [← band_smooth hR]
    exact (hasSum_band hc _ _).tsum_eq
  · filter_upwards [eventually_ge_atTop (q.totalDegree + 1)] with m hm
    rw [← hq _ q le_rfl, smooth, map_sum, sum_inner]
    symm
    rw [← Finset.sum_subset (Finset.range_subset_range.mpr
      (show q.totalDegree + 1 ≤ 2 * m by omega))]
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [map_smul, real_inner_smul_left, Projection.cutoff_eq_one, one_mul]
      have := Finset.mem_range.mp hk
      omega
    · intro k _ hk
      rw [map_smul, real_inner_smul_left, hz q.totalDegree k (by
        have := Finset.mem_range.not.mp hk
        omega) q le_rfl, mul_zero]

omit [DecidableEq P] [Fintype P] in
/-- A positive lower bound of the coefficients on the box. -/
theorem exists_lower (hc : Bands R r B c g) (p : P) : ∃ e : ℝ, 0 < e ∧ ∀ t : P → ℝ,
    (∀ q, 0 ≤ t q) → (∀ q, t q ≤ R) → e ≤ g p t := by
  rcases isEmpty_or_nonempty (P → Set.Icc (0 : ℝ) R) with h | h
  · refine ⟨1, one_pos, fun t h0 h1 => (h.false fun q => ⟨t q, h0 q, h1 q⟩).elim⟩
  obtain ⟨s, -, hs⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (onBox R (g p)).continuous.continuousOn
  refine ⟨g p (len s), hc.pos p _ (fun q => (s q).property.1) fun q => (s q).property.2,
    fun t h0 h1 => ?_⟩
  exact hs (Set.mem_univ (fun q => ⟨t q, h0 q, h1 q⟩ : P → Set.Icc (0 : ℝ) R))

/-- Orthogonality to the operators of all lengths. -/
theorem inner_jacobi_eq_zero (hR : 0 < R) (hc : Bands R r B c g) {y : Room P n R}
    {w : MvPolynomial P ℝ → Room P n R}
    (hw : ∀ φ ψ, ⟪trace n R φ, w ψ⟫_ℝ = form n R g φ ψ) (h0 : ∀ ψ, ⟪y, w ψ⟫_ℝ = 0) (p : P)
    (q : MvPolynomial P ℝ) : ⟪y, trace n R (jacobi n R p q)⟫_ℝ = 0 := by
  obtain ⟨A, hA, hy⟩ := exists_smooth hR hc hw h0
  obtain ⟨e, he, hg⟩ := exists_lower hc p
  let f (φ : MvPolynomial P ℝ) := flat n R (val (slab R p * (pderiv p φ * pderiv p φ)))
  have hn (p : P) (φ : MvPolynomial P ℝ) (t : P → ℝ) (h0 : ∀ q, 0 ≤ t q) (h1 : ∀ q, t q ≤ R) :
      0 ≤ val (slab R p * (pderiv p φ * pderiv p φ)) t := by
    rw [map_mul, map_mul]
    exact mul_nonneg (slab_nonneg p h0 h1) (mul_self_nonneg _)
  have h1 (φ : MvPolynomial P ℝ) : e * f φ ≤ form n R g φ φ := by
    have h2 (q : P) : 0 ≤ flat n R (val (slab R q * (pderiv q φ * pderiv q φ)) * g q) :=
      flat_nonneg fun t h0 h1 => mul_nonneg (hn q φ t h0 h1) (hc.pos q t h0 h1).le
    refine le_trans ?_ (Finset.single_le_sum (fun q _ => h2 q) (Finset.mem_univ p))
    refine (LinearMap.map_smul (flat n R) e _).symm.le.trans (flat_mono fun t h0 h1 => ?_)
    change e * val (slab R p * (pderiv p φ * pderiv p φ)) t ≤
      val (slab R p * (pderiv p φ * pderiv p φ)) t * g p t
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hg t h0 h1) (hn p φ t h0 h1)
  have h2 : Tendsto (fun m => f (A m)) atTop (𝓝 0) := by
    have h3 := hA.div_const e
    rw [zero_div] at h3
    refine squeeze_zero (fun m => flat_nonneg fun t h0 h1 => hn p (A m) t h0 h1) (fun m => ?_) h3
    rw [le_div_iff₀ he, mul_comm]
    exact h1 (A m)
  have h3 : Tendsto (fun m => ⟪trace n R (A m), trace n R (jacobi n R p q)⟫_ℝ) atTop (𝓝 0) := by
    have h4 : Tendsto (fun m => √(f (A m)) * √(f q)) atTop (𝓝 0) := by
      have := h2.sqrt.mul_const √(f q)
      rwa [Real.sqrt_zero, zero_mul] at this
    refine squeeze_zero_norm (fun m => ?_) h4
    rw [inner_trace, flat_jacobi hR, Real.norm_eq_abs]
    have h5 := flat_slab_le (n := n) (R := R) p (A m) q (F := 1) (b := 1)
      (fun t _ _ => (abs_one).le) zero_le_one
    rw [mul_one, one_mul] at h5
    exact h5
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h3
  filter_upwards [hy (jacobi n R p q)] with m hm
  exact hm.symm

/-- A reading orthogonal to the drift is constant. -/
theorem constant_of_orthogonal (hR : 0 < R) (hc : Bands R r B c g) {y : Room P n R}
    {w : MvPolynomial P ℝ → Room P n R}
    (hw : ∀ φ ψ, ⟪trace n R φ, w ψ⟫_ℝ = form n R g φ ψ) (h0 : ∀ ψ, ⟪y, w ψ⟫_ℝ = 0)
    (q : MvPolynomial P ℝ) : ⟪y, trace n R q⟫_ℝ * flat n R (val (1 : MvPolynomial P ℝ)) =
      ⟪y, trace n R 1⟫_ℝ * flat n R (val q) := by
  let L : MvPolynomial P ℝ →ₗ[ℝ] ℝ := flat n R (val (1 : MvPolynomial P ℝ)) •
    ((innerSL ℝ y).toLinearMap.comp (trace n R)) -
      ⟪y, trace n R 1⟫_ℝ • ((flat n R).comp val.toLinearMap)
  have hL (q : MvPolynomial P ℝ) : L q = flat n R (val (1 : MvPolynomial P ℝ)) *
      ⟪y, trace n R q⟫_ℝ - ⟪y, trace n R 1⟫_ℝ * flat n R (val q) := rfl
  have h1 (p : P) (q : MvPolynomial P ℝ) : L (jacobi n R p q) = 0 := by
    have h2 := flat_jacobi (n := n) hR p 1 q
    have h3 : pderiv p (1 : MvPolynomial P ℝ) = 0 := (pderiv p).map_one_eq_zero
    rw [h3, zero_mul, mul_zero, map_zero, map_zero, one_mul] at h2
    rw [hL, h2, inner_jacobi_eq_zero hR hc hw h0, mul_zero, mul_zero, sub_zero]
  have h2 (m : ℕ) (s : P →₀ ℕ) (hs : (s.sum fun _ e => e) = m) : L (monomial s 1) = 0 := by
    induction m generalizing s with
    | zero =>
      have h3 : s = 0 := by
        rw [Finsupp.sum_fintype _ _ fun _ => rfl, Finset.sum_eq_zero_iff] at hs
        exact Finsupp.ext fun q => hs q (Finset.mem_univ q)
      rw [h3, monomial_zero', C_1, hL]
      ring
    | succ m ih =>
      have h3 : ∃ p, s p ≠ 0 := by
        by_contra h
        push Not at h
        rw [Finsupp.sum_fintype _ _ fun _ => rfl, Finset.sum_eq_zero fun q _ => h q] at hs
        exact absurd hs (Nat.succ_ne_zero m).symm
      obtain ⟨p, hp⟩ := h3
      have h4 : s - Finsupp.single p 1 + Finsupp.single p 1 = s :=
        tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hp))
      have h5 : ((s - Finsupp.single p 1).sum fun _ e => e) = m := by
        rw [← h4, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
          Finsupp.sum_single_index rfl] at hs
        omega
      have h6 := h1 p (monomial s 1)
      rw [jacobi_monomial, pderiv_monomial, one_mul, map_sub, ← smul_eq_C_mul, ← smul_eq_C_mul,
        map_smul, map_smul, show (monomial (s - Finsupp.single p 1) ((s p : ℕ) : ℝ) :
          MvPolynomial P ℝ) = ((s p : ℕ) : ℝ) • monomial (s - Finsupp.single p 1) 1 by
            rw [smul_monomial, smul_eq_mul, mul_one], map_smul, ih _ h5, smul_zero, smul_zero,
        sub_zero, smul_eq_mul] at h6
      refine (mul_eq_zero.mp h6).resolve_left (ne_of_gt ?_)
      have : (0 : ℝ) < s p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp)
      unfold rung
      positivity
  have h3 : L q = 0 := by
    rw [← support_sum_monomial_coeff q, map_sum]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [show (monomial s (q.coeff s) : MvPolynomial P ℝ) = q.coeff s • monomial s 1 by
      rw [smul_monomial, smul_eq_mul, mul_one], map_smul, h2 _ s rfl, smul_zero]
  rw [hL] at h3
  linarith only [h3]


end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial
end
