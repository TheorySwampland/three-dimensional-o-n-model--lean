module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Domination.Flux

/-! Block averages as sums of edge differences, section 3, item 2 of
research/critical-state/work/moderate.md. The difference between a site and its block of
side `R` has a table of square at most `9 R^2` per unit weight, and the difference
between a block and the whole torus has a table of square at most `121 / R`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Domination

open PhaseDiagram StatMech.FrontierA

variable {k : ℕ}

/-- The average over the cube of side `R` with the lowest corner `x`. -/
def block (R : ℕ) (u : DyadicTorus k → ℝ) (x : DyadicTorus k) : ℝ :=
  ((R : ℝ) ^ 3)⁻¹ * ∑ v : Fin 3 → Fin R, u (x + cell k fun i => v i)

theorem card_cube (R : ℕ) : (Fintype.card (Fin 3 → Fin R) : ℝ) = (R : ℝ) ^ 3 := by simp

/-- The differences between the sites and their blocks. -/
theorem carried_block (w : DyadicTorus k → ℝ) {R : ℕ} (hR : 0 < R) :
    Carried (3 * R * size w) fun u => ∑ x, w x * (u x - block R u x) := by
  have : NeZero R := ⟨hR.ne'⟩
  have hw := size_nonneg w
  have h := Carried.mean (by positivity) fun v : Fin 3 → Fin R =>
    carried_shift w (v := fun i => v i) (R := R) fun i => (v i).isLt.le
  refine h.congr fun u => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hc : (R : ℝ) ^ 3 ≠ 0 := by positivity
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, block, card_cube, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, card_cube]
  field_simp

theorem cell_injective {R : ℕ} (hR : R ≤ 2 ^ (k+2)) :
    Function.Injective fun v : Fin 3 → Fin R => cell k fun i => v i := by
  intro v v' h
  funext i
  have h1 := congrArg ZMod.val (congrFun h i)
  simp only [cell] at h1
  rw [ZMod.val_natCast_of_lt ((v i).isLt.trans_le hR),
    ZMod.val_natCast_of_lt ((v' i).isLt.trans_le hR)] at h1
  exact Fin.ext h1

/-- The uniform weight of a cube. -/
theorem exists_cube_weight {R : ℕ} (hR0 : 0 < R) (hR : R ≤ 2 ^ (k+2)) (x : DyadicTorus k) :
    ∃ w : DyadicTorus k → ℝ, size w ^ 2 = ((R : ℝ) ^ 3)⁻¹ ∧
      ∀ u : DyadicTorus k → ℝ, ∑ y, w y * u y = block R u x := by
  classical
  let e : (Fin 3 → Fin R) ↪ DyadicTorus k :=
    ⟨fun v => x + cell k fun i => v i, (add_right_injective x).comp (cell_injective hR)⟩
  have h (f : DyadicTorus k → ℝ) (c : ℝ) :
      ∑ y, (if y ∈ Finset.univ.map e then c * f y else 0) =
        c * ∑ v : Fin 3 → Fin R, f (x + cell k fun i => v i) := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_map, Finset.mul_sum]
    rfl
  have hc : (R : ℝ) ^ 3 ≠ 0 := by positivity
  refine ⟨fun y => if y ∈ Finset.univ.map e then ((R : ℝ) ^ 3)⁻¹ else 0, ?_, fun u => ?_⟩
  · have h1 := h (fun _ => ((R : ℝ) ^ 3)⁻¹) ((R : ℝ) ^ 3)⁻¹
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_cube, mul_inv_cancel₀ hc,
      mul_one] at h1
    refine (size_sq _).trans (Eq.trans (Finset.sum_congr rfl fun y _ => ?_) h1)
    by_cases h' : y ∈ Finset.univ.map e
    · rw [ite_eq_left h', ite_eq_left h', sq]
    · rw [ite_eq_right h', ite_eq_right h', sq, mul_zero]
  · rw [block, ← h]
    exact Finset.sum_congr rfl fun y _ => by rw [ite_mul, zero_mul]

/-- A cube of twice the side is the mean of eight cubes. -/
theorem block_double (R : ℕ) (u : DyadicTorus k → ℝ) (x : DyadicTorus k) :
    block (2 * R) u x = (8:ℝ)⁻¹ * ∑ e : Fin 3 → Fin 2, block R u (x + cell k fun i => R * e i) := by
  let E : (Fin 3 → Fin 2) × (Fin 3 → Fin R) ≃ (Fin 3 → Fin (2 * R)) :=
    (Equiv.arrowProdEquivProdArrow _ _ _).symm.trans
      (Equiv.arrowCongr (Equiv.refl _) finProdFinEquiv)
  have hE (p : (Fin 3 → Fin 2) × (Fin 3 → Fin R)) :
      x + cell k (fun i => E p i) = x + cell k (fun i => R * p.1 i) + cell k fun i => p.2 i := by
    rw [add_assoc]
    congr 1
    funext i
    have h : (E p i : ℕ) = p.2 i + R * p.1 i := rfl
    rw [Pi.add_apply, cell, cell, cell, h]
    push_cast
    ring
  simp only [block]
  rw [← Equiv.sum_comp E, Fintype.sum_prod_type]
  simp only [hE, ← Finset.mul_sum]
  push_cast
  rw [mul_pow, mul_inv]
  norm_num
  ring

/-- The difference between a cube and the cube of twice the side. -/
theorem carried_double {R : ℕ} (hR0 : 0 < R) (hR : R ≤ 2 ^ (k+2)) (x : DyadicTorus k) :
    Carried (3 * (√R)⁻¹) fun u => block R u x - block (2 * R) u x := by
  obtain ⟨w, hw, hu⟩ := exists_cube_weight hR0 hR x
  have hw' : R * size w = (√R)⁻¹ := by
    have hR' : (0:ℝ) < R := Nat.cast_pos.mpr hR0
    refine (sq_eq_sq₀ (mul_nonneg hR'.le (size_nonneg w)) (by positivity)).mp ?_
    rw [mul_pow, hw, inv_pow, Real.sq_sqrt hR'.le]
    field_simp
  have h := Carried.mean (mul_nonneg (by positivity) (size_nonneg w)) fun e : Fin 3 → Fin 2 =>
    carried_shift w (v := fun i => R * e i) (R := R) fun i => by
      have := (e i).isLt
      nlinarith
  rw [mul_assoc, hw'] at h
  refine h.congr fun u => ?_
  have h1 (a : DyadicTorus k) : block R (fun y => u (y + a)) x = block R u (x + a) := by
    simp only [block, add_right_comm]
  simp only [mul_sub, Finset.sum_sub_distrib, hu, h1]
  rw [block_double]
  simp

/-- The difference between a cube of dyadic side and the whole torus. -/
theorem carried_full (x : DyadicTorus k) {i : ℕ} (hi : i ≤ k + 2) :
    Carried (11 * (√((2:ℝ) ^ i))⁻¹) fun u => block (2 ^ i) u x - block (2 ^ (k+2)) u x := by
  induction hi using Nat.decreasingInduction with
  | self =>
    have h := (carried_zero (k := k)).mono le_rfl (s := 11 * (√((2:ℝ) ^ (k+2)))⁻¹) (by positivity)
    exact h.congr fun u => sub_self _
  | of_succ i hi ih =>
    have h1 := carried_double (k := k) (R := 2 ^ i) (by positivity)
      (Nat.pow_le_pow_right two_pos hi.le) x
    have h2 := h1.add (by positivity) ih (by positivity)
    push_cast at h2
    refine (h2.mono (by positivity) ?_).congr fun u => ?_
    · have h3 : (√((2:ℝ) ^ (i+1)))⁻¹ ≤ 8 / 11 * (√((2:ℝ) ^ i))⁻¹ := by
        have h4 : (0:ℝ) < √((2:ℝ) ^ i) := by positivity
        have h5 : 11 / 8 ≤ √(2:ℝ) := Real.le_sqrt_of_sq_le (by norm_num)
        rw [pow_succ, Real.sqrt_mul (by positivity), mul_inv, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr h4.le)
        rw [inv_le_comm₀ (by positivity) (by norm_num)]
        norm_num
        linarith
      linarith
    · rw [← pow_succ' 2 i]
      ring

/-- The largest cube is the whole torus. -/
theorem block_full (u : DyadicTorus k → ℝ) (x : DyadicTorus k) :
    block (2 ^ (k+2)) u x = (Fintype.card (DyadicTorus k) : ℝ)⁻¹ * ∑ y, u y := by
  have hb : Function.Bijective fun v : Fin 3 → Fin (2 ^ (k+2)) => x + cell k fun i => v i := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨(add_right_injective x).comp (cell_injective le_rfl), ?_⟩
    simp [ZMod.card]
  have hc : (Fintype.card (DyadicTorus k) : ℝ) = ((2 ^ (k+2) : ℕ) : ℝ) ^ 3 := by
    rw [← card_cube, Fintype.card_of_bijective hb]
  rw [block, hc, hb.sum_comp u]

/-- The table of the differences between the sites and their blocks. -/
theorem exists_block_table (w : DyadicTorus k → ℝ) {R : ℕ} (hR : 0 < R) :
    ∃ g : DyadicTorus k × Fin 3 → ℝ, (∀ u : DyadicTorus k → ℝ,
      ∑ x, w x * (u x - block R u x) =
        ∑ e, g e * (u e.1 - u (Large.target (dyadicProjection k) e))) ∧
      ∑ e, g e ^ 2 ≤ 9 * (R : ℝ) ^ 2 * ∑ x, w x ^ 2 := by
  obtain ⟨g, h1, h2⟩ := carried_block w hR
  refine ⟨g, h1, h2.trans_eq ?_⟩
  rw [mul_pow, size_sq]
  ring

/-- The table of the difference between a block and the whole torus. -/
theorem exists_full_table (x : DyadicTorus k) {i : ℕ} (hi : i ≤ k + 2) :
    ∃ g : DyadicTorus k × Fin 3 → ℝ, (∀ u : DyadicTorus k → ℝ,
      block (2 ^ i) u x - block (2 ^ (k+2)) u x =
        ∑ e, g e * (u e.1 - u (Large.target (dyadicProjection k) e))) ∧
      ∑ e, g e ^ 2 ≤ 121 / (2:ℝ) ^ i := by
  obtain ⟨g, h1, h2⟩ := carried_full x hi
  refine ⟨g, h1, h2.trans_eq ?_⟩
  rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
  norm_num [div_eq_mul_inv]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Domination
end
