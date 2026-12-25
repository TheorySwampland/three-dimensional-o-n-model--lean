module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep.Proper
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep.PairingGuess

/-! The variance of the sum of squares over the visited sites, moderate.md,
section 四. For every outcome of the coins the centred sum is approximated by readings.
Averaging the coins turns the sum into the estimator, so the variance is the pairing of
the estimator with the readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep.Visit

open MeasureTheory

variable {I C : Type} {n m : ℕ} [Fintype I] [Fintype C] [DecidableEq I] [DecidableEq C]
  {V : Visit I C n m} {D : Data I C} {K K' : ℝ}

omit [Fintype I] [Fintype C] [DecidableEq I] [DecidableEq C] in
theorem sum_chance_one (V : Visit I C n m) : ∑ ω, V.chance ω = 1 := by
  have h := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset Bool))
    fun _ b => if b then V.p else 1 - V.p
  rw [Fintype.piFinset_univ] at h
  refine h.symm.trans (Finset.prod_eq_one fun i _ => ?_)
  simp

omit [Fintype C] in
/-- (D) of Input.lean from (A), (B) and (C). -/
theorem Valid.variance_bound (hD : D.Valid) (hV : V.Valid D K) (hA : SquareBound D)
    (hB : SolveBound D) (hP : V.PairBound D K') : V.VarianceBound D (2 * K') := by
  have := hD.probability
  let Q (z : Table I C) : ℝ := ∑ i, V.height i z ^ 2
  let q : ℝ := ∫ y, Q y ∂D.law
  let S (ω : Fin n → Bool) (z : Table I C) : ℝ := ∑ i, V.guess ω i z
  have hQ : Tame Q := Tame.sum _ fun i _ => (Valid.tame_height i).pow 2
  have hc : Tame fun z => Q z - q := hQ.sub (.const q)
  have hS (ω) : Tame (S ω) := Tame.sum _ fun i _ => hV.tame_guess ω i
  have hc0 (ω : Fin n → Bool) : 0 ≤ V.chance ω := V.chance_nonneg hV.p_pos.le hV.p_le ω
  let W : ℝ := ∫ z, (Q z - q) ^ 2 ∂D.law
  let B : ℝ := ∑ ω, V.chance ω * ∫ z, S ω z ^ 2 ∂D.law
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun ω _ =>
    mul_nonneg (hc0 ω) (integral_nonneg fun z => sq_nonneg _)
  have h1 (z : Table I C) : ∑ ω, V.chance ω * S ω z = Q z := by
    simp only [S, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [V.sum_chance i]
    simp only [hV.guess_mean]
    rw [← Finset.sum_mul, sum_chance_one, one_mul]
  have h2 : W = ∑ ω, V.chance ω * ∫ z, S ω z * (Q z - q) ∂D.law := by
    have h3 : ∫ z, q * (Q z - q) ∂D.law = 0 := by
      rw [integral_const_mul, integral_sub (hQ.integrable hD) (integrable_const _)]
      simp [q]
    calc
      W = ∫ z, Q z * (Q z - q) ∂D.law - ∫ z, q * (Q z - q) ∂D.law := by
        rw [← integral_sub ((hQ.mul hc).integrable hD) ((hc.const_mul q).integrable hD)]
        exact integral_congr_ae (ae_of_all _ fun z => by ring)
      _ = ∫ z, ∑ ω, V.chance ω * (S ω z * (Q z - q)) ∂D.law := by
        rw [h3, sub_zero]
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        simp only [← h1 z, Finset.sum_mul, mul_assoc]
      _ = _ := by
        rw [integral_finsetSum _ fun ω _ => (((hS ω).mul hc).const_mul _).integrable hD]
        simp only [integral_const_mul]
  have h4 (t : ℝ) (ht : 0 < t) : W ≤ K' * V.total D + 1 / 2 * W + t ^ 2 / 2 + t / 2 * (B + 1) := by
    obtain ⟨w, w', w'', h5, h6⟩ := hB (Step n m) Q hQ (t ^ 2) (by positivity)
    have h7 (ω) := h5 (V.scheme ω) hV.proper
    let r (ω) := readings D (V.scheme ω) (w (V.scheme ω)) (w' (V.scheme ω))
    have hr (ω) : Tame (r ω) := Tame.sum _ fun j _ =>
      hD.tame_flux ((h7 ω).1.smooth j).tame ((h7 ω).1.smooth j).tame'
    let G (ω) (z : Table I C) := Q z - q - r ω z
    have hG (ω) : Tame (G ω) := hc.sub (hr ω)
    have hG2 (ω) : ∫ z, G ω z ^ 2 ∂D.law ≤ t ^ 2 := (h7 ω).2
    have h8 := hP (fun ω => w (V.scheme ω)) (fun ω => w' (V.scheme ω))
      (fun ω => w'' (V.scheme ω)) (fun ω => (h7 ω).1) fun ω ω' j h =>
        h6 _ _ j fun i hi => ⟨rfl, h i hi⟩
    have h9 (ω) : energy D (V.scheme ω) (w (V.scheme ω)) (w' (V.scheme ω)) ≤
        2 * W + 2 * t ^ 2 := by
      refine (hA _ _ hV.proper _ _ _ (h7 ω).1).trans ?_
      have h10 : ∫ z, r ω z ^ 2 ∂D.law ≤ ∫ z, (2 * (Q z - q) ^ 2 + 2 * G ω z ^ 2) ∂D.law := by
        refine integral_mono (((hr ω).pow 2).integrable hD)
          ((((hc.pow 2).const_mul 2).add (((hG ω).pow 2).const_mul 2)).integrable hD) fun z => ?_
        simp only [G]
        nlinarith only [sq_nonneg (Q z - q + (Q z - q - r ω z))]
      rw [integral_add (((hc.pow 2).const_mul 2).integrable hD)
        ((((hG ω).pow 2).const_mul 2).integrable hD), integral_const_mul, integral_const_mul] at h10
      linarith only [h10, hG2 ω]
    have h11 (ω) : ∫ z, S ω z * (Q z - q) ∂D.law ≤ ∫ z, S ω z * r ω z ∂D.law +
        (t / 2 * ∫ z, S ω z ^ 2 ∂D.law + t / 2) := by
      have h12 : ∫ z, S ω z * (Q z - q) ∂D.law ≤
          ∫ z, (S ω z * r ω z + (t / 2 * S ω z ^ 2 + 1 / (2 * t) * G ω z ^ 2)) ∂D.law := by
        refine integral_mono (((hS ω).mul hc).integrable hD) ((((hS ω).mul (hr ω)).add
          ((((hS ω).pow 2).const_mul _).add (((hG ω).pow 2).const_mul _))).integrable hD)
            fun z => ?_
        have h13 : t / 2 * S ω z ^ 2 + 1 / (2 * t) * G ω z ^ 2 - S ω z * G ω z =
            1 / (2 * t) * (t * S ω z - G ω z) ^ 2 := by
          field_simp
          ring
        have h14 : 0 ≤ 1 / (2 * t) * (t * S ω z - G ω z) ^ 2 := by positivity
        have h15 : S ω z * (Q z - q) = S ω z * r ω z + S ω z * G ω z := by
          simp only [G]
          ring
        linarith only [h13, h14, h15]
      rw [integral_add (((hS ω).mul (hr ω)).integrable hD) ((((hS ω).pow 2).const_mul _).add
        (((hG ω).pow 2).const_mul _) |>.integrable hD), integral_add
          ((((hS ω).pow 2).const_mul _).integrable hD) ((((hG ω).pow 2).const_mul _).integrable hD),
        integral_const_mul, integral_const_mul] at h12
      have h16 : 1 / (2 * t) * ∫ z, G ω z ^ 2 ∂D.law ≤ t / 2 :=
        (mul_le_mul_of_nonneg_left (hG2 ω) (by positivity)).trans_eq (by field_simp)
      linarith only [h12, h16]
    have h17 := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (h11 ω) (hc0 ω)
    have h18 := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (h9 ω) (hc0 ω)
    rw [← Finset.sum_mul, sum_chance_one, one_mul] at h18
    have h19 : ∑ ω, V.chance ω * (∫ z, S ω z * r ω z ∂D.law +
        (t / 2 * ∫ z, S ω z ^ 2 ∂D.law + t / 2)) =
        ∑ ω, V.chance ω * ∫ z, S ω z * r ω z ∂D.law + (t / 2 * B + t / 2) := by
      simp only [mul_add, Finset.sum_add_distrib]
      rw [← Finset.sum_mul, sum_chance_one, one_mul, Finset.mul_sum]
      simp only [mul_left_comm (t / 2)]
    rw [h19, ← h2] at h17
    change ∑ ω, V.chance ω * ∫ z, S ω z * r ω z ∂D.law ≤ _ at h8
    linarith only [h8, h17, h18]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hB2 : 0 < B + 2 := by linarith
  let t := min 1 (ε / (B + 2))
  have ht : 0 < t := lt_min one_pos (div_pos hε hB2)
  have ht1 : t ≤ 1 := min_le_left _ _
  have ht2 : t * (B + 2) ≤ ε := (le_div_iff₀ hB2).mp (min_le_right _ _)
  have h5 := h4 t ht
  change W ≤ 2 * K' * V.total D + ε
  nlinarith only [h5, ht, ht1, ht2]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep.Visit
end
