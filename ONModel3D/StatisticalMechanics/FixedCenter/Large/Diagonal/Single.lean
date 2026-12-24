module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal.Test

/-! The square of the test at one site, with the exact remainder kept as a sum
of squares, and the commutation of tests at different sites,
uniform-phase-diagram/arm/diagonal.md, (8) and (9). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal

open Function MeasureTheory

variable {V : Type} [DecidableEq V] [Fintype V] {B : V → V → ℝ} {g : V}

/-- A function which reads neither the charge nor the radius at `i`. -/
def FreeOf (i : V) (φ : Field V) : Prop :=
  (∀ r r', φ r = φ r') ∧ ∀ r R s, φ r (update R i s) = φ r R

omit [Fintype V] in
theorem act_rad_mul {i : V} {φ : Field V} (h : FreeOf i φ) (F : Field V) :
    act (rad i) (φ * F) = φ * act (rad i) F := by
  rw [act_rad, act_rad]
  funext r
  ext R
  change ∫ s in (0 : ℝ)..R i, s * (φ r (update R i s) * F r (update R i s)) =
    φ r R * ∫ s in (0 : ℝ)..R i, s * F r (update R i s)
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ => ?_
  rw [h.2]
  ring

omit [Fintype V] in
theorem act_move_mul {φ : Field V} (h : ∀ r r', φ r = φ r') (x y : V) (F : Field V) :
    act (move x y) (φ * F) = φ * act (move x y) F := by
  funext r
  rw [act_move]
  change φ r * F r + φ (r + hop x y) * F (r + hop x y) = φ r * act (move x y) F r
  rw [act_move, h (r + hop x y) r, mul_add]

/-- Blocks at other sites commute with multiplication. -/
theorem act_blocks_mul (A : Finset V) {φ : Field V} (h : ∀ i ∈ A, FreeOf i φ)
    (hr : ∀ r r', φ r = φ r') (F : Field V) :
    act (∏ i ∈ A, block B g i) (φ * F) = φ * act (∏ i ∈ A, block B g i) F := by
  let M : Submonoid (Word V) :=
    { carrier := {p | ∀ F, act p (φ * F) = φ * act p F}
      mul_mem' := fun {p q} hp hq F => by
        rw [show act (p * q) = act p * act q from map_mul act p q]
        change act p (act q (φ * F)) = φ * act p (act q F)
        rw [hq, hp]
      one_mem' := fun F => by
        rw [map_one]
        rfl }
  have h1 : ∏ i ∈ A, block B g i ∈ M := Submonoid.prod_mem M fun i hi =>
    M.mul_mem (fun F => act_rad_mul (h i hi) F)
      (Submonoid.prod_mem M fun p _ F => act_move_mul hr p.1 p.2 F)
  exact h1 F

omit [Fintype V] in
theorem edge_update {i y j : V} (hi : i ≠ j) (hy : y ≠ j) (r : V → ℤ) (R : V → ℝ) (s : ℝ) :
    edge B i y r (update R j s) = edge B i y r R := by
  change B i y * (update R j s i * update R j s y) = B i y * (R i * R y)
  rw [update_of_ne hi, update_of_ne hy]

theorem coef_update {i j : V} (hi : i ≠ j) (hj : j ∉ near B g i) (D : Finset (V × V)) (u : ℝ)
    (r : V → ℤ) (R : V → ℝ) (s : ℝ) : coef B g i D u r (update R j s) = coef B g i D u r R := by
  change (if D = ∅ then tilt u else 0) + ∑ y ∈ near B g i, _ =
    (if D = ∅ then tilt u else 0) + ∑ y ∈ near B g i, _
  congr 1
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [edge_update hi (fun h => hj (h ▸ hy))]

theorem coef_charge (i : V) (D : Finset (V × V)) (u : ℝ) (r r' : V → ℤ) :
    coef B g i D u r = coef B g i D u r' := rfl

/-- The coefficients of a test are free of the radii at sites which are not neighbours. -/
theorem freeOf_coef {i j : V} (hi : i ≠ j) (hj : j ∉ near B g i) (D : Finset (V × V)) (u : ℝ) :
    FreeOf j (coef B g i D u) :=
  ⟨coef_charge i D u, fun r R s => coef_update hi hj D u r R s⟩

omit [Fintype V] in
theorem freeOf_sqr {i j : V} (h : i ≠ j) : FreeOf j (sqr i) :=
  ⟨fun _ _ => rfl, fun r R s => by
    change update R j s i ^ 2 = R i ^ 2
    rw [update_of_ne h]⟩

theorem probe_mul {i : V} {φ : Field V} (h : FreeOf i φ) (F : Field V) :
    probe B g i (φ * F) = φ * probe B g i F := by
  funext r
  ext R
  change probe B g i (φ * F) r R = φ r R * probe B g i F r R
  rw [probe_apply, probe_apply, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ => ?_
  have h1 (D : Finset (V × V)) : coef B g i D u r R * freeze i u (total D) (φ * F) r R =
      φ r R * (coef B g i D u r R * freeze i u (total D) F r R) := by
    change _ * (φ (r + total D) (update R i (R i * u)) * F (r + total D) (update R i (R i * u))) =
      φ r R * (_ * F (r + total D) (update R i (R i * u)))
    rw [h.2, h.1 (r + total D) r]
    ring
  simp only [h1, ← Finset.mul_sum]
  exact mul_left_comm _ _ _

theorem probe_freeze {i j : V} (hi : i ≠ j) (hj : j ∉ near B g i) (u : ℝ) (e : V → ℤ)
    (F : Field V) : probe B g i (freeze j u e F) = freeze j u e (probe B g i F) := by
  funext r
  ext R
  rw [probe_apply, freeze_apply, probe_apply]
  refine intervalIntegral.integral_congr fun t _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun D _ => ?_
  rw [coef_update hi hj, coef_charge i D t (r + e) r]
  congr 1
  rw [freeze_apply, freeze_apply, freeze_apply, update_of_ne hi.symm, update_of_ne hi,
    update_comm hi, add_right_comm]

/-- The bound of the test at a site with at most `d` edges of strength at most `K`. -/
def cap (d : ℕ) (K : ℝ) : ℝ := 2 ^ (2 * d) * (2 + d * K) ^ 2

theorem cap_pos {d : ℕ} {K : ℝ} (hK : 0 ≤ K) : 0 < cap d K := by
  unfold cap
  positivity

theorem card_ring_le (i : V) : (ring B g i).card ≤ 2 * (near B g i).card := by
  refine (Finset.card_union_le _ _).trans ?_
  rw [two_mul]
  exact add_le_add Finset.card_image_le Finset.card_image_le

theorem sum_coef_sq_le (hB : Coupling B) {i : V} {d : ℕ} {K : ℝ} (hK : 0 ≤ K)
    (hd : (near B g i).card ≤ d) (hu : ∀ y, B i y ≤ K) {u : ℝ} (h01 : u ∈ Set.Icc (0 : ℝ) 1)
    (r : V → ℤ) {R : V → ℝ} (hR : R ∈ box V) :
    ∑ D ∈ (ring B g i).powerset, coef B g i D u r R ^ 2 ≤ cap d K := by
  have he (y : V) : |half u * edge B i y r R| ≤ 1 / 2 * K := by
    have h1 : 0 ≤ edge B i y r R := mul_nonneg (hB.nonneg i y) (mul_nonneg (hR i).1 (hR y).1)
    have h2 : edge B i y r R ≤ K := by
      refine (mul_le_of_le_one_right (hB.nonneg i y) ?_).trans (hu y)
      exact (mul_le_mul (hR i).2 (hR y).2 (hR y).1 zero_le_one).trans_eq (one_mul 1)
    rw [abs_mul, abs_of_nonneg h1]
    exact mul_le_mul (abs_half_le h01) h2 h1 (by norm_num)
  have hz (c : Prop) [Decidable c] (a b : ℝ) (h : |a| ≤ b) : |if c then a else 0| ≤ b := by
    split_ifs
    · exact h
    · rw [abs_zero]
      exact (abs_nonneg _).trans h
  have h1 (D : Finset (V × V)) : |coef B g i D u r R| ≤ 2 + d * K := by
    refine (abs_add_le _ _).trans (add_le_add (hz _ _ _ (abs_tilt_le h01)) ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _y ∈ near B g i, K := by
          refine Finset.sum_le_sum fun y _ => ?_
          refine (abs_add_le _ _).trans ?_
          linarith only [hz (D = {(i, y)}) _ _ (he y), hz (D = {(y, i)}) _ _ (he y)]
      _ = (near B g i).card * K := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ d * K := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) hK
  have h2 : ((ring B g i).powerset.card : ℝ) ≤ 2 ^ (2 * d) := by
    rw [Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat]
    exact pow_le_pow_right₀ (by norm_num) ((card_ring_le i).trans (Nat.mul_le_mul_left 2 hd))
  calc _ ≤ ∑ _D ∈ (ring B g i).powerset, (2 + d * K) ^ 2 :=
        Finset.sum_le_sum fun D _ => sq_le_sq' (abs_le.mp (h1 D)).1 (abs_le.mp (h1 D)).2
    _ = (ring B g i).powerset.card * (2 + d * K) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ cap d K := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)

/-- What remains of a function after its test is removed. -/
def rest (B : V → V → ℝ) (g : V) (l : ℝ) (i : V) (D : Finset (V × V)) (f : Field V) (u : ℝ) :
    Field V := freeze i u (total D) f - l • (coef B g i D u * probe B g i f)

theorem continuous_coef (i : V) (D : Finset (V × V)) (r : V → ℤ) :
    Continuous fun p : ℝ × (V → ℝ) => coef B g i D p.1 r p.2 := by
  have h1 (y : V) : Continuous fun p : ℝ × (V → ℝ) => half p.1 * edge B i y r p.2 :=
    (half.continuous.comp continuous_fst).mul ((edge B i y r).continuous.comp continuous_snd)
  refine Continuous.add ?_ (continuous_finsetSum _ fun y _ => Continuous.add ?_ ?_)
  · split_ifs
    · exact tilt.continuous.comp continuous_fst
    · exact continuous_const
  all_goals
    split_ifs
    · exact h1 y
    · exact continuous_const

/-- The weighted squares of the remainders as a family. -/
def leftover (B : V → V → ℝ) (g : V) (l : ℝ) (i : V) (D : Finset (V × V)) (f : Field V) : Path V :=
  fun r => ⟨fun p => p.1 * (rest B g l i D f p.1 r p.2) ^ 2, by
    have h1 : Continuous fun p : ℝ × (V → ℝ) => freeze i p.1 (total D) f r p.2 :=
      (f (r + total D)).continuous.comp (continuous_snd.update i
        (((continuous_apply i).comp continuous_snd).mul continuous_fst))
    exact continuous_fst.mul ((h1.sub (continuous_const.mul ((continuous_coef i D r).mul
      ((probe B g i f r).continuous.comp continuous_snd)))).pow 2)⟩

/-- The square of the test and the squares of the remainders. -/
theorem single_site (hB : Coupling B) {i : V} {d : ℕ} {K : ℝ} (hK : 0 ≤ K)
    (hd : (near B g i).card ≤ d) (hu : ∀ y, B i y ≤ K) (f : Field V) (r : V → ℤ) {R : V → ℝ}
    (hR : R ∈ box V) :
    (cap d K)⁻¹ * (probe B g i f r R) ^ 2 +
        ∑ D ∈ (ring B g i).powerset, avg (leftover B g (cap d K)⁻¹ i D f) r R ≤
      ∑ D ∈ (ring B g i).powerset, dilate i (total D) unit (f * f) r R := by
  let l := (cap d K)⁻¹
  let w := probe B g i f r R
  let P := (ring B g i).powerset
  let a (D : Finset (V × V)) (u : ℝ) : ℝ := freeze i u (total D) f r R
  let k (D : Finset (V × V)) (u : ℝ) : ℝ := coef B g i D u r R
  have ha (D) : Continuous (a D) := (f (r + total D)).continuous.comp
    (continuous_const.update i (continuous_const.mul continuous_id))
  have hk (D) : Continuous (k D) :=
    (continuous_coef i D r).comp (continuous_id.prodMk continuous_const)
  let e (D : Finset (V × V)) (u : ℝ) : ℝ := u * (a D u - l * (k D u * w)) ^ 2
  have he (D) : Continuous (e D) :=
    continuous_id.mul (((ha D).sub (continuous_const.mul ((hk D).mul continuous_const))).pow 2)
  let S (u : ℝ) : ℝ := u * ∑ D ∈ P, k D u * a D u
  have hS : Continuous S := continuous_id.mul (continuous_finsetSum _ fun D _ => (hk D).mul (ha D))
  have hw : ∫ u in (0 : ℝ)..1, S u = w := (probe_apply i f r R).symm
  have hl : 0 < l := inv_pos.mpr (cap_pos hK)
  have h1 (u : ℝ) (h01 : u ∈ Set.Icc (0 : ℝ) 1) :
      2 * l * w * S u - l * w ^ 2 + ∑ D ∈ P, e D u ≤ ∑ D ∈ P, u * (a D u * a D u) := by
    have h2 : ∑ D ∈ P, k D u ^ 2 ≤ cap d K := sum_coef_sq_le hB hK hd hu h01 r hR
    have h3 : u * (l ^ 2 * w ^ 2 * ∑ D ∈ P, k D u ^ 2) ≤ l * w ^ 2 := by
      have h4 : l ^ 2 * w ^ 2 * ∑ D ∈ P, k D u ^ 2 ≤ l ^ 2 * w ^ 2 * cap d K :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      have h5 : l ^ 2 * w ^ 2 * cap d K = l * w ^ 2 := by
        have : l * cap d K = 1 := inv_mul_cancel₀ (cap_pos hK).ne'
        linear_combination (l * w ^ 2) * this
      have h6 : 0 ≤ l ^ 2 * w ^ 2 * ∑ D ∈ P, k D u ^ 2 :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun D _ => sq_nonneg _)
      exact (mul_le_of_le_one_left h6 h01.2).trans (h4.trans_eq h5)
    have h7 : ∑ D ∈ P, e D u = ∑ D ∈ P, u * (a D u * a D u) - 2 * l * w * S u +
        u * (l ^ 2 * w ^ 2 * ∑ D ∈ P, k D u ^ 2) := by
      simp only [S, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun D _ => by ring
    rw [h7]
    linarith only [h3]
  have hc1 : Continuous fun u => 2 * l * w * S u := continuous_const.mul hS
  have hc2 : Continuous fun u => 2 * l * w * S u - l * w ^ 2 := hc1.sub continuous_const
  have hc3 : Continuous fun u => ∑ D ∈ P, e D u := continuous_finsetSum P fun D _ => he D
  have hc4 (D) : Continuous fun u : ℝ => u * (a D u * a D u) :=
    continuous_id.mul ((ha D).mul (ha D))
  have hc5 : Continuous fun u => ∑ D ∈ P, u * (a D u * a D u) :=
    continuous_finsetSum P fun D _ => hc4 D
  have hc6 : Continuous fun u => 2 * l * w * S u - l * w ^ 2 + ∑ D ∈ P, e D u := hc2.add hc3
  have h2 : ∫ u in (0 : ℝ)..1, (2 * l * w * S u - l * w ^ 2 + ∑ D ∈ P, e D u) ≤
      ∫ u in (0 : ℝ)..1, ∑ D ∈ P, u * (a D u * a D u) :=
    intervalIntegral.integral_mono_on zero_le_one (hc6.intervalIntegrable 0 1)
      (hc5.intervalIntegrable 0 1) h1
  have h3 : ∫ u in (0 : ℝ)..1, (2 * l * w * S u - l * w ^ 2 + ∑ D ∈ P, e D u) =
      l * w ^ 2 + ∑ D ∈ P, ∫ u in (0 : ℝ)..1, e D u := by
    have h5 : ∫ u in (0 : ℝ)..1, (2 * l * w * S u - l * w ^ 2 + ∑ D ∈ P, e D u) =
        (∫ u in (0 : ℝ)..1, (2 * l * w * S u - l * w ^ 2)) + ∫ u in (0 : ℝ)..1, ∑ D ∈ P, e D u :=
      intervalIntegral.integral_add (hc2.intervalIntegrable 0 1) (hc3.intervalIntegrable 0 1)
    have h6 : ∫ u in (0 : ℝ)..1, (2 * l * w * S u - l * w ^ 2) =
        (∫ u in (0 : ℝ)..1, 2 * l * w * S u) - ∫ _u in (0 : ℝ)..1, l * w ^ 2 :=
      intervalIntegral.integral_sub (hc1.intervalIntegrable 0 1)
        (continuous_const.intervalIntegrable 0 1)
    rw [h5, h6, intervalIntegral.integral_const_mul, hw,
      intervalIntegral.integral_finsetSum fun D _ => (he D).intervalIntegrable 0 1,
      intervalIntegral.integral_const, sub_zero, one_smul]
    ring
  have h4 : ∫ u in (0 : ℝ)..1, ∑ D ∈ P, u * (a D u * a D u) =
      ∑ D ∈ P, ∫ u in (0 : ℝ)..1, u * (a D u * a D u) :=
    intervalIntegral.integral_finsetSum fun D _ => (hc4 D).intervalIntegrable 0 1
  rw [h4] at h2
  exact h3.symm.trans_le h2

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal
end
