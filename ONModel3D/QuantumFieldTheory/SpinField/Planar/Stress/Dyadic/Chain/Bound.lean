module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Definition

/-!
# Dimensionless bounds for the affine chain

The local rotation moment is linear in the displacement. The pair
coefficient costs two powers of the cutoff and the triangle costs
three, independently of the number of other sensors.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain

open QFTInfra.Foundation Matrix

theorem coord (v : Point 2) (i : Fin 3) : |v i| ≤ ‖v‖ :=
  (Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm v i)

theorem cross_bound (u v : Point 2) :
    ‖u ⨯₃ v‖ ≤ 2 * ‖u‖ * ‖v‖ := by
  have h (a b c d : Fin 3) : |u a * v b - u c * v d| ≤ 2 * ‖u‖ * ‖v‖ := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, mul_assoc, two_mul]
    exact add_le_add (mul_le_mul (coord u a) (coord v b) (abs_nonneg _) (norm_nonneg _))
      (mul_le_mul (coord u c) (coord v d) (abs_nonneg _) (norm_nonneg _))
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Real.norm_eq_abs, cross_apply]
  fin_cases i <;> apply h

theorem mul_bound {A : Tensor} {K : ℝ} (hK : 0 ≤ K)
    (ha : ∀ i j, |A i j| ≤ K) (u : Point 2) : ‖A *ᵥ u‖ ≤ 3 * K * ‖u‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Real.norm_eq_abs, Matrix.mulVec, dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin 3, K * ‖u‖ := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [abs_mul]
      exact mul_le_mul (ha i j) (coord u j) (abs_nonneg _) hK
    _ = 3 * K * ‖u‖ := by simp [mul_assoc]

theorem probe_bound (b : Label) : ‖(probe b).1‖ ≤ 1 ∧ ‖(probe b).2‖ ≤ 1 := by
  have he : ‖(Pi.single b.2 1 : Point 2)‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    simp only [Pi.single_apply]
    split <;> simp
  unfold probe
  dsimp only
  split <;> simp [he]

theorem test_bound (b : Label) (u : Point 2) : |(probe b).1 ⬝ᵥ u| ≤ ‖u‖ := by
  by_cases h : b.1 = 0
  · simpa only [probe, h, ↓reduceIte, single_dotProduct, one_mul] using coord u b.2
  · simp [probe, h]

private theorem center_bound {M : ℝ} {u v : Point 2}
    (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ M) : ‖center u v‖ ≤ M := by
  rw [center, norm_smul, Real.norm_eq_abs]
  norm_num
  linarith [norm_add_le u v]

private theorem sub_bound {M : ℝ} {u v : Point 2}
    (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ M) : ‖u - v‖ ≤ 2 * M :=
  (norm_sub_le _ _).trans ((add_le_add hu hv).trans_eq (two_mul _).symm)

private theorem moment_bound {M : ℝ} (hM : 1 ≤ M) {u v : Point 2}
    (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ M) (b : Label) :
    ‖moment u v (probe b)‖ ≤ 5 * M := by
  unfold moment
  calc
    _ ≤ 1 + 2 * ‖(probe b).1‖ * ‖v - u‖ :=
      (norm_add_le _ _).trans (add_le_add (probe_bound b).2 (cross_bound _ _))
    _ ≤ 1 + 2 * 1 * (2 * M) := by
      gcongr
      · exact (probe_bound b).1
      · exact sub_bound hv hu
    _ ≤ 5 * M := by linarith

theorem pair_bound {M K : ℝ} (hM : 1 ≤ M) (hK : 0 ≤ K)
    {A : Tensor} (ha : ∀ i j, |A i j| ≤ K)
    {u v : Point 2} (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ M) (b c : Label) :
    |pair A u v (probe b) (probe c)| ≤ 60 * K * M ^ 2 := by
  let m := center u v
  have hm : ‖m‖ ≤ M := center_bound hu hv
  have h (i j : Label) {x : Point 2} (hx : ‖x‖ ≤ M) :
      |(probe j).1 ⬝ᵥ ((A *ᵥ (v - u)) ⨯₃ moment m x (probe i))| ≤
        60 * K * M ^ 2 := by
    calc
      _ ≤ 2 * ‖A *ᵥ (v - u)‖ * ‖moment m x (probe i)‖ :=
        (test_bound _ _).trans (cross_bound _ _)
      _ ≤ 2 * (3 * K * (2 * M)) * (5 * M) := by
        gcongr
        · exact (mul_bound hK ha _).trans
            (mul_le_mul_of_nonneg_left (sub_bound hv hu) (by positivity))
        · exact moment_bound hM hm hx i
      _ = _ := by ring
  dsimp only [pair]
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    ((abs_sub _ _).trans ((add_le_add (h b c hu) (h c b hv)).trans_eq (mul_two _).symm))

private theorem vertex_bound (r w : Point 2) (b c : Label) :
    |vertex r w (probe b).1 (probe c).1| ≤ 2 * ‖w‖ * ‖r‖ := by
  unfold vertex
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, mul_assoc, two_mul]
  exact add_le_add (mul_le_mul (test_bound b w) (test_bound c r) (abs_nonneg _) (norm_nonneg _))
    (mul_le_mul (test_bound c w) (test_bound b r) (abs_nonneg _) (norm_nonneg _))

theorem edge_bound {M K : ℝ} (hM : 1 ≤ M) (hK : 0 ≤ K)
    {A : Tensor} (ha : ∀ i j, |A i j| ≤ K)
    {x : Fin 3 → Point 2} (hx : ∀ i, ‖x i‖ ≤ M) (b : Fin 3 → Label)
    {u v t : Point 2} (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ M) (ht : ‖t‖ ≤ M) :
    |edge A x (probe ∘ b) u v t| ≤ 60 * K * M ^ 3 := by
  let m := center u v
  let d := (1 / 6 : ℝ) • ((u - t) + (v - t))
  let w := (A *ᵥ d) ⨯₃ (v - u)
  have hd : ‖d‖ ≤ 2 / 3 * M := by
    dsimp only [d]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)]
    linarith [norm_add_le (u - t) (v - t), sub_bound hu ht, sub_bound hv ht]
  have hw : ‖w‖ ≤ 8 * K * M ^ 2 := by
    calc
      _ ≤ 2 * ‖A *ᵥ d‖ * ‖v - u‖ := cross_bound _ _
      _ ≤ 2 * (3 * K * (2 / 3 * M)) * (2 * M) := by
        gcongr
        · exact (mul_bound hK ha _).trans (mul_le_mul_of_nonneg_left hd (by positivity))
        · exact sub_bound hv hu
      _ = _ := by ring
  have h (i j k : Fin 3) :
      |vertex (moment m (x i) (probe (b i))) w (probe (b j)).1 (probe (b k)).1|
        ≤ 80 * K * M ^ 3 := by
    refine (vertex_bound _ _ _ _).trans ?_
    calc
      _ ≤ 2 * (8 * K * M ^ 2) * (5 * M) := by
        gcongr
        exact moment_bound hM (center_bound hu hv) (hx i) _
      _ = _ := by ring
  dsimp only [edge, Function.comp_apply]
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
  exact (abs_add_le _ _).trans ((add_le_add
    ((abs_add_le _ _).trans (add_le_add (h 0 1 2) (h 1 2 0))) (h 2 0 1)).trans_eq (by ring))

theorem weight_bound_of_entry (n : ℕ) {A : Tensor}
    {M K : ℝ} (hM : 1 ≤ M) (hK : 0 ≤ K) (ha : ∀ i j, |A i j| ≤ K)
    {x : Fin n → Point 2} (hx : ∀ i, ‖x i‖ ≤ M) (b : Fin n → Label) :
    |weight n A x b| ≤ 180 * K * M ^ 3 := by
  by_cases h₂ : n = 2
  · subst n
    refine (pair_bound hM hK ha (hx 0) (hx 1) (b 0) (b 1)).trans ?_
    gcongr <;> norm_num
  by_cases h₃ : n = 3
  · subst n
    rw [weight_three, triangle]
    have h (i j k : Fin 3) := edge_bound hM hK ha hx b (hx i) (hx j) (hx k)
    exact (abs_add_le _ _).trans ((add_le_add
      ((abs_add_le _ _).trans (add_le_add (h 0 1 2) (h 1 2 0))) (h 2 0 1)).trans_eq (by ring))
  rw [weight_zero h₂ h₃, abs_zero]
  positivity

theorem weight_bound (n : ℕ) (c : Part) {M : ℝ} (hM : 1 ≤ M)
    {x : Fin n → Point 2} (hx : ∀ i, ‖x i‖ ≤ M) (b : Fin n → Label) :
    |weight n (polarization c) x b| ≤ 4096 * M ^ 3 := by
  have ha : ∀ i j, |polarization c i j| ≤ 1 := by
    intro i j
    cases c <;> fin_cases i <;> fin_cases j <;> norm_num [polarization]
  exact (weight_bound_of_entry n hM zero_le_one ha hx b).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
