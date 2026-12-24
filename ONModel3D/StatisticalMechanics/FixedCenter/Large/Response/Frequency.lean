module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.FrequencyBound

/-! The square sum of a function on a three-dimensional dyadic torus whose
Fourier coefficients are bounded by a constant and by the inverse dispersion,
uniform-phase-diagram/ordering/bubble.md (3). The high momenta are summed over
dyadic shells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Response

open PhaseDiagram StatMech.FrontierA

variable {k : ℕ}

private theorem sum_union_le {ι : Type*} [DecidableEq ι] {A B : Finset ι} {f : ι → ℝ}
    (hf : ∀ p, 0 ≤ f p) : ∑ p ∈ A ∪ B, f p ≤ ∑ p ∈ A, f p + ∑ p ∈ B, f p := by
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun p _ => hf p)

def inverse (p : DyadicTorus k) : ℝ :=
  (isingTorusCharacterDispersion (isingTorusMomentumChar p))⁻¹

theorem inverse_nonneg {p : DyadicTorus k} (hp : p ≠ 0) : 0 ≤ inverse p :=
  inv_nonneg.mpr (isingTorusCharacterDispersion_pos_of_ne_zero _
    ((isingTorusMomentumChar_eq_zero_iff p).not.mpr hp)).le

/-- The momenta off the origin and outside the cube of half-side `M`. -/
def high (k M : ℕ) : Finset (DyadicTorus k) :=
  Finset.univ.filter fun p => p ≠ 0 ∧ p ∉ isingTorusLowMomentum 3 k M

theorem high_empty {M : ℕ} (hM : isingDyadicSide k / 2 ≤ M) : high k M = ∅ := by
  refine Finset.filter_eq_empty_iff.mpr fun p _ h => h.2 ?_
  rw [isingTorusLowMomentum_mem_iff]
  exact ⟨h.1, fun i => (ZMod.natAbs_valMinAbs_le (p i)).trans hM⟩

theorem high_step {C : ℝ} (hC : ∀ M, 1 ≤ M → M ≤ isingDyadicSide k / 2 →
      1 / (isingDyadicSide k : ℝ)^3 * ∑ p ∈ isingTorusLowMomentum 3 k M, inverse p ≤
        C * (M / isingDyadicSide k)) {M M' : ℕ} (h1 : 1 ≤ M) (hle : M ≤ M') (h2 : M' ≤ 2 * M)
    (hs : M' ≤ isingDyadicSide k / 2) :
    1 / (isingDyadicSide k : ℝ)^3 * ∑ p ∈ high k M, inverse p ^ 2 ≤
      C / 8 * (isingDyadicSide k / M) +
        1 / (isingDyadicSide k : ℝ)^3 * ∑ p ∈ high k M', inverse p ^ 2 := by
  let s : ℝ := isingDyadicSide k
  have hs0 : 0 < s := (by exact_mod_cast isingDyadicSide_pos k : (0:ℝ) < isingDyadicSide k)
  have hM : (0:ℝ) < M := by exact_mod_cast h1
  have hsub : high k M ⊆ (high k M).filter (· ∈ isingTorusLowMomentum 3 k M') ∪ high k M' := by
    intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    by_cases hl : p ∈ isingTorusLowMomentum 3 k M'
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hl⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp'.1, hl⟩)
  have hsum := (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun p _ _ => sq_nonneg (inverse p))).trans (sum_union_le fun p => sq_nonneg (inverse p))
  have hshell : ∑ p ∈ (high k M).filter (· ∈ isingTorusLowMomentum 3 k M'), inverse p ^ 2 ≤
      s^2 / (16 * M^2) * ∑ p ∈ isingTorusLowMomentum 3 k M', inverse p := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun p hp => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (fun p hp => (Finset.mem_filter.mp hp).2) fun p hp _ => ?_)
    · obtain ⟨hp, _⟩ := Finset.mem_filter.mp hp
      obtain ⟨-, h0, hn⟩ := Finset.mem_filter.mp hp
      rw [sq]
      refine mul_le_mul_of_nonneg_right
        ((isingTorusCharacterDispersion_inverse_le_of_not_lowMomentum p h0 hn).trans ?_)
        (inverse_nonneg h0)
      refine div_le_div_of_nonneg_left (sq_nonneg s) (by positivity) ?_
      push_cast
      gcongr
      linarith
    · exact mul_nonneg (by positivity)
        (inverse_nonneg ((isingTorusLowMomentum_mem_iff p).mp hp).1)
  have hl := hC M' (h1.trans hle) hs
  have hr : (M' : ℝ) ≤ 2 * M := by exact_mod_cast h2
  have hC0 : 0 ≤ C := by
    have := (mul_nonneg (by positivity : (0:ℝ) ≤ 1 / s^3)
      (Finset.sum_nonneg fun p hp => inverse_nonneg
        ((isingTorusLowMomentum_mem_iff p).mp hp).1)).trans hl
    have hq : (0:ℝ) < M' / s := div_pos (by exact_mod_cast h1.trans hle) hs0
    exact nonneg_of_mul_nonneg_left this hq
  calc
    _ ≤ 1 / s^3 * (s^2 / (16 * M^2) * ∑ p ∈ isingTorusLowMomentum 3 k M', inverse p +
        ∑ p ∈ high k M', inverse p ^ 2) := by
      gcongr
      exact hsum.trans (by gcongr)
    _ = s^2 / (16 * M^2) * (1 / s^3 * ∑ p ∈ isingTorusLowMomentum 3 k M', inverse p) +
        1 / s^3 * ∑ p ∈ high k M', inverse p ^ 2 := by ring
    _ ≤ s^2 / (16 * M^2) * (C * (2 * M / s)) + 1 / s^3 * ∑ p ∈ high k M', inverse p ^ 2 := by
      refine add_le_add (mul_le_mul_of_nonneg_left (hl.trans ?_) (by positivity)) le_rfl
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hr hs0.le) hC0
    _ = _ := by
      field_simp
      ring

theorem high_sum {C : ℝ} (hC : ∀ M, 1 ≤ M → M ≤ isingDyadicSide k / 2 →
      1 / (isingDyadicSide k : ℝ)^3 * ∑ p ∈ isingTorusLowMomentum 3 k M, inverse p ≤
        C * (M / isingDyadicSide k)) (hC0 : 0 ≤ C) (n : ℕ) :
    ∀ M, 1 ≤ M → isingDyadicSide k / 2 ≤ M + n →
      1 / (isingDyadicSide k : ℝ)^3 * ∑ p ∈ high k M, inverse p ^ 2 ≤
        C / 4 * (isingDyadicSide k / M) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro M h1 hn
    have hM : (0:ℝ) < M := by exact_mod_cast h1
    have hs0 : (0:ℝ) < isingDyadicSide k := by exact_mod_cast isingDyadicSide_pos k
    by_cases hc : isingDyadicSide k / 2 ≤ M
    · rw [high_empty hc, Finset.sum_empty, mul_zero]
      positivity
    by_cases h2 : 2 * M ≤ isingDyadicSide k / 2
    · have hs := high_step hC h1 (by omega) le_rfl h2
      have hi := ih (n - M) (by omega) (2*M) (by omega) (by omega)
      refine (hs.trans (add_le_add le_rfl hi)).trans_eq ?_
      push_cast
      field_simp
      ring
    · have hs := high_step hC (M' := isingDyadicSide k / 2) h1 (by omega) (by omega) le_rfl
      rw [high_empty le_rfl, Finset.sum_empty, mul_zero, add_zero] at hs
      refine hs.trans ?_
      gcongr
      norm_num

/-- A frequency cutoff at the scale `X^(-1/2)`. -/
theorem exists_sum_sq_le (A : ℝ) (hA : 0 ≤ A) :
    ∃ K : ℝ, 0 < K ∧ ∀ (k : ℕ) (G : DyadicTorus k → ℝ) (X : ℝ), 0 < X → (∑ x, G x ^ 2 ≤ X) →
      (∀ χ, Complex.normSq (finiteTorusFourierCoeff G χ) ≤ X^2) →
      (∀ χ, χ ≠ 0 → Complex.normSq (finiteTorusFourierCoeff G χ) ≤
        (A / isingTorusCharacterDispersion χ)^2) →
      ∑ x, G x ^ 2 ≤ K * (Real.sqrt X + X^2 / Fintype.card (DyadicTorus k)) := by
  obtain ⟨C, hC, hlow⟩ := isingTorusLowMomentum_inverseDispersion_le (d := 3) (by decide)
  refine ⟨4 + 1 + 2 * A * C + A^2 * (C / 4), by positivity, fun k G X hX h1 hb hd => ?_⟩
  let s : ℝ := isingDyadicSide k
  have hs0 : 0 < s := (by exact_mod_cast isingDyadicSide_pos k : (0:ℝ) < isingDyadicSide k)
  have hs4 : 4 ≤ isingDyadicSide k := by
    rw [isingDyadicSide_eq, pow_add]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have hcard : (Fintype.card (DyadicTorus k) : ℝ) = s^3 :=
    (by exact_mod_cast isingDyadicTorus_card 3 k :
      (Fintype.card (DyadicTorus k) : ℝ) = (isingDyadicSide k : ℝ)^3)
  have hq : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX
  have hqq : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hX.le
  rw [hcard]
  by_cases h16 : X ≤ 16
  · have h4 : Real.sqrt X ≤ 4 := by
      rw [Real.sqrt_le_left (by norm_num)]
      linarith
    have hX4 : X ≤ 4 * Real.sqrt X := by nlinarith only [hqq, h4, hq]
    have h0 : 0 ≤ X^2 / s^3 := by positivity
    have hK : 4 ≤ 4 + 1 + 2 * A * C + A^2 * (C / 4) := by
      nlinarith only [mul_nonneg hA hC.le, mul_nonneg (sq_nonneg A) hC.le]
    calc
      _ ≤ 4 * Real.sqrt X := h1.trans hX4
      _ ≤ 4 * (Real.sqrt X + X^2 / s^3) := by linarith
      _ ≤ _ := by gcongr
  have h16 : 16 < X := lt_of_not_ge h16
  have hq4 : 4 < Real.sqrt X := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith
  let M : ℕ := ⌈s / Real.sqrt X⌉₊
  have hM1 : 1 ≤ M := Nat.one_le_ceil_iff.mpr (div_pos hs0 hq)
  have hMr : s / Real.sqrt X ≤ M := Nat.le_ceil _
  have hMu : (M:ℝ) ≤ s / Real.sqrt X + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hM2 : M ≤ isingDyadicSide k / 2 := by
    rw [Nat.le_div_iff_mul_le (by decide)]
    have hh : s / Real.sqrt X ≤ s / 4 := div_le_div_of_nonneg_left hs0.le (by norm_num) hq4.le
    have h4s : (4:ℝ) ≤ s := (by exact_mod_cast hs4 : (4:ℝ) ≤ isingDyadicSide k)
    have : (M:ℝ) * 2 ≤ (isingDyadicSide k : ℝ) := (by linarith : (M:ℝ) * 2 ≤ s)
    exact_mod_cast this
  have hMp : (0:ℝ) < M := by exact_mod_cast hM1
  let w (p : DyadicTorus k) := Complex.normSq (finiteTorusFourierCoeff G (isingTorusMomentumChar p))
  have hsum : (∑ p, w p) = s^3 * ∑ x, G x ^ 2 := by
    rw [← hcard]
    exact (Equiv.sum_comp isingTorusMomentumEquiv
      (fun χ => Complex.normSq (finiteTorusFourierCoeff G χ))).trans (Periodic.parseval G)
  have hw0 (p : DyadicTorus k) (hp : p ≠ 0) : w p ≤ (A * inverse p)^2 :=
    hd _ ((isingTorusMomentumChar_eq_zero_iff p).not.mpr hp)
  have hcover : (Finset.univ : Finset (DyadicTorus k)) ⊆
      ({0} ∪ isingTorusLowMomentum 3 k M) ∪ high k M := by
    intro p _
    by_cases hp : p = 0
    · simp [hp]
    by_cases hl : p ∈ isingTorusLowMomentum 3 k M
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hl)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp, hl⟩)
  have hw (p) : 0 ≤ w p := Complex.normSq_nonneg _
  have hsplit : ∑ p, w p ≤ X^2 + ∑ p ∈ isingTorusLowMomentum 3 k M, X * (A * inverse p) +
      ∑ p ∈ high k M, A^2 * inverse p ^ 2 := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hcover fun p _ _ => hw p).trans
      ((sum_union_le hw).trans (add_le_add
        ((sum_union_le hw).trans (add_le_add ?_ ?_)) ?_))
    · rw [Finset.sum_singleton]
      exact hb _
    · refine Finset.sum_le_sum fun p hp => ?_
      have hp0 := ((isingTorusLowMomentum_mem_iff p).mp hp).1
      have hi := mul_nonneg hA (inverse_nonneg hp0)
      have ha := hb (isingTorusMomentumChar p)
      have hc := hw0 p hp0
      refine (sq_le_sq₀ (hw p) (mul_nonneg hX.le hi)).mp ?_
      calc
        w p ^ 2 = w p * w p := sq _
        _ ≤ X^2 * (A * inverse p)^2 := mul_le_mul ha hc (hw p) (sq_nonneg _)
        _ = _ := by ring
    · refine Finset.sum_le_sum fun p hp => ?_
      exact (hw0 p (Finset.mem_filter.mp hp).2.1).trans_eq (mul_pow _ _ _)
  have hL := hlow k M hM1 hM2
  rw [show 3 - 2 = (1 : ℕ) from rfl, pow_one] at hL
  have hH := high_sum (k := k) (C := C) (fun M a b => by
    have := hlow k M a b
    rwa [show 3 - 2 = (1 : ℕ) from rfl, pow_one] at this) hC.le
    (isingDyadicSide k / 2) M hM1 (by omega)
  have hsM : s / M ≤ Real.sqrt X := by
    rw [div_le_iff₀ hMp, mul_comm]
    exact (div_le_iff₀ hq).mp hMr
  have hMs : X * (M / s) ≤ 2 * (Real.sqrt X + X^2 / s^3) := by
    have hx : X * (M / s) ≤ Real.sqrt X + X / s := by
      calc
        _ ≤ X * ((s / Real.sqrt X + 1) / s) := by gcongr
        _ = X / Real.sqrt X + X / s := by field_simp
        _ = _ := by rw [Real.div_sqrt]
    have hy : X / s ≤ Real.sqrt X + X^2 / s^3 := by
      by_cases hc : Real.sqrt X ≤ s
      · have : X / s ≤ Real.sqrt X := by
          rw [div_le_iff₀ hs0]
          nlinarith only [hqq, hc, hq]
        have : 0 ≤ X^2 / s^3 := by positivity
        linarith
      · have hc' : s^2 ≤ X := by nlinarith only [hqq, lt_of_not_ge hc, hs0]
        have : X / s ≤ X^2 / s^3 := by
          rw [div_le_div_iff₀ hs0 (by positivity)]
          nlinarith only [mul_le_mul_of_nonneg_left hc' (mul_pos hX hs0).le]
        linarith
    have : 0 ≤ X^2 / s^3 := by positivity
    linarith
  have h0 : 0 ≤ X^2 / s^3 := by positivity
  have hfin : ∑ x, G x ^ 2 ≤ X^2 / s^3 +
      A * X * (1 / s^3 * ∑ p ∈ isingTorusLowMomentum 3 k M, inverse p) +
      A^2 * (1 / s^3 * ∑ p ∈ high k M, inverse p ^ 2) := by
    rw [hsum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hsplit
    have : ∑ x, G x ^ 2 = 1 / s^3 * (s^3 * ∑ x, G x ^ 2) := by field_simp
    rw [this]
    refine (mul_le_mul_of_nonneg_left hsplit (by positivity)).trans_eq ?_
    ring
  refine hfin.trans ?_
  calc
    _ ≤ X^2 / s^3 + A * X * (C * (M / s)) + A^2 * (C / 4 * (s / M)) :=
      add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hL (mul_nonneg hA hX.le)))
        (mul_le_mul_of_nonneg_left hH (sq_nonneg A))
    _ = X^2 / s^3 + A * C * (X * (M / s)) + A^2 * (C / 4) * (s / M) := by ring
    _ ≤ X^2 / s^3 + A * C * (2 * (Real.sqrt X + X^2 / s^3)) +
        A^2 * (C / 4) * (Real.sqrt X + X^2 / s^3) := by
      gcongr
      linarith
    _ ≤ _ := by nlinarith only [h0, hq]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Response
end
