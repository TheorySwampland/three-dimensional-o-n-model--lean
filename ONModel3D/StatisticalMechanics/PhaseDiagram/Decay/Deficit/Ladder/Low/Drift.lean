module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low.Square
import Mathlib.Algebra.Order.Star.Real

/-! The means over the phases, and the square norm of the drift of the frozen third
cumulants. slow/triangle.md (3), positive/single.md, the section on the second and the third order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low

open Matrix Finset Schatten

variable {V : Type} [Fintype V] [DecidableEq V] {K m : ℕ}

/-- The root of the mean of the squares over the phases. -/
def root (a : Fin m → ℝ) : ℝ := √((∑ u, a u ^ 2) / m)

theorem root_nonneg (a : Fin m → ℝ) : 0 ≤ root a := Real.sqrt_nonneg _

theorem root_sq (a : Fin m → ℝ) : root a ^ 2 = (∑ u, a u ^ 2) / m :=
  Real.sq_sqrt (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg m))

theorem root_mono {a b : Fin m → ℝ} (ha : ∀ u, 0 ≤ a u) (h : ∀ u, a u ≤ b u) : root a ≤ root b :=
  Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (sum_le_sum fun u _ => pow_le_pow_left₀ (ha u) (h u) 2)
    (Nat.cast_nonneg m))

/-- The mean is at most the root of the mean of the squares. -/
theorem mean_le_root (a : Fin m → ℝ) : (∑ u, a u) / m ≤ root a := by
  refine Real.le_sqrt_of_sq_le ?_
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; simp
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have h1 := sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) a
  simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at h1
  rw [div_pow, div_le_div_iff₀ (by positivity) hm']
  nlinarith

/-- Minkowski's inequality with one constant. -/
theorem root_le {a c : Fin m → ℝ} {b : ℝ} (hc : ∀ u, 0 ≤ c u) (hb : 0 ≤ b)
    (h : ∀ u, c u ≤ a u + b) : root c ≤ root a + b := by
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (root_nonneg a) hb, ?_⟩
  have h1 := mean_le_root a
  have h2 := root_sq a
  have h3 : (∑ u, c u ^ 2) / m ≤ (∑ u, (a u + b)^2) / m := div_le_div_of_nonneg_right
    (sum_le_sum fun u _ => pow_le_pow_left₀ (hc u) (h u) 2) (Nat.cast_nonneg m)
  refine h3.trans ?_
  have h4 : ∑ u, (a u + b)^2 = ∑ u, a u ^ 2 + 2 * b * ∑ u, a u + m * b^2 := by
    simp only [add_sq, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_sum]
    congr 2
    exact sum_congr rfl fun u _ => by ring
  have h5 : (m * b^2) / (m:ℝ) ≤ b^2 := by
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm; simp [sq_nonneg]
    · have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
      rw [mul_div_cancel_left₀ _ hm']
  rw [h4, add_div, add_div, ← h2]
  have h6 : 2 * b * (∑ u, a u) / (m:ℝ) = 2 * b * ((∑ u, a u) / m) := by ring
  rw [h6]
  nlinarith [mul_le_mul_of_nonneg_left h1 hb]

theorem root_const_le {b : ℝ} (hb : 0 ≤ b) : root (fun _ : Fin m => b) ≤ b := by
  have h := root_le (m := m) (a := fun _ => 0) (c := fun _ => b) (fun _ => hb) hb fun _ => by simp
  refine h.trans_eq ?_
  simp [root]

theorem phaseMean_root {R C : Type} [Fintype R] [Fintype C] [DecidableEq C] {l : ℝ} (hl : 0 ≤ l)
    (T : Fin m → Matrix R C ℝ) : √(l * phaseMean T) = √l * root fun u => norm 4 (T u) := by
  rw [Real.sqrt_mul hl]; rfl

/-- Two matrices of three slots with another order have the same square norm. -/
theorem norm_two_swap (A : Matrix V (V × V) ℝ) :
    norm 2 (Matrix.of fun x (p : V × V) => A p.1 (x,p.2)) = norm 2 A := by
  refine (sq_eq_sq₀ (norm_nonneg 2 _) (norm_nonneg 2 _)).mp ?_
  simp only [norm_two_sq, of_apply, Fintype.sum_prod_type]
  exact sum_comm

theorem norm_two_cycle (A : Matrix V (V × V) ℝ) :
    norm 2 (Matrix.of fun x (p : V × V) => A p.2 (x,p.1)) = norm 2 A := by
  refine (sq_eq_sq₀ (norm_nonneg 2 _) (norm_nonneg 2 _)).mp ?_
  simp only [norm_two_sq, of_apply, Fintype.sum_prod_type]
  rw [show ∑ x, ∑ y, ∑ z, A z (x,y) ^ 2 = ∑ x, ∑ z, ∑ y, A z (x,y) ^ 2 from
    sum_congr rfl fun x _ => sum_comm]
  exact sum_comm

omit [DecidableEq V] in
/-- The products of two entries of one row have at most the square of the norm. -/
theorem norm_double_le [DecidableEq V] (L : Matrix (Fin K) V ℝ) :
    norm 4 (Matrix.of fun k (p : V × V) => L k p.1 * L k p.2) ≤ norm 4 L ^ 2 := by
  have h1 (M : Matrix (Fin K) V ℝ) : norm 4 M ^ 4 = ∑ k, ∑ k', (M * Mᵀ) k k' ^ 2 := by
    rw [← Schatten.norm_transpose (p := 4) (by norm_num) M, norm_four_pow, transpose_transpose]
  have h2 (M : Matrix (Fin K) (V × V) ℝ) : norm 4 M ^ 4 = ∑ k, ∑ k', (M * Mᵀ) k k' ^ 2 := by
    rw [← Schatten.norm_transpose (p := 4) (by norm_num) M, norm_four_pow, transpose_transpose]
  refine le_of_pow_le_pow_left₀ four_ne_zero (sq_nonneg _) ?_
  rw [h2, ← pow_mul, show 2*4 = 4*2 from rfl, pow_mul, h1, sq]
  have h3 (k k' : Fin K) : ((Matrix.of fun k (p : V × V) => L k p.1 * L k p.2) *
      (Matrix.of fun k (p : V × V) => L k p.1 * L k p.2)ᵀ) k k' = (L * Lᵀ) k k' ^ 2 := by
    simp only [Matrix.mul_apply, of_apply, transpose_apply, Fintype.sum_prod_type, sq, sum_mul_sum]
    exact sum_congr rfl fun y _ => sum_congr rfl fun z _ => by ring
  simp only [h3]
  have h4 (k k' : Fin K) : (L * Lᵀ) k k' ^ 2 ≤ ∑ i, ∑ j, (L * Lᵀ) i j ^ 2 :=
    (single_le_sum (f := fun j => (L * Lᵀ) k j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ k')).trans
      (single_le_sum (f := fun i => ∑ j, (L * Lᵀ) i j ^ 2)
        (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ k))
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun k' _ => ?_
  rw [sq ((L * Lᵀ) k k' ^ 2)]
  exact mul_le_mul_of_nonneg_right (h4 k k') (sq_nonneg _)

/-- The square norm of the cubic part, with the first slot restricted. -/
theorem cube_le (F : Flow V K) (s : V → ℕ) (P : V → Prop) :
    norm 2 (keep (fun x _ => P x) (F.cube s)) ≤
      norm 4 (keep (fun _ x => P x) (F.rowOne s)) * norm 4 (F.rowOne s) ^ 2 := by
  have h1 : keep (fun x _ => P x) (F.cube s) = (keep (fun _ x => P x) (F.rowOne s))ᵀ *
      Matrix.of fun k (p : V × V) => F.rowOne s k p.1 * F.rowOne s k p.2 := by
    refine Matrix.ext fun x p => ?_
    simp only [keep, of_apply, Matrix.mul_apply, transpose_apply, Flow.cube]
    split_ifs <;> simp
  rw [h1]
  refine (norm_mul_le (p := 4) (q := 4) (by norm_num) (by norm_num) (by norm_num) _ _).trans ?_
  rw [Schatten.norm_transpose (p := 4) (by norm_num)]
  exact mul_le_mul_of_nonneg_left (norm_double_le _) (norm_nonneg 4 _)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low
end
