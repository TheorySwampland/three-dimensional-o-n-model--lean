module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Triangle.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Create.Block
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Star.Real

/-! The rows of a kernel at the times of the observations, in terms of the kernels frozen
at one phase: all sites of a face pass a phase together, so a later endpoint only truncates the
frozen matrix. See slow/triangle.md (2), (4) and the section on the frozen tables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low

open Matrix Finset Schatten

variable {X Z C : Type} [Fintype X] [Fintype Z] [Fintype C] [DecidableEq C] {K m : ℕ}

/-- The steps are the pairs of a site and a phase. The time `start x u` is before the reading of
`x` in the phase `u`, and it is common to the sites which are read together: a reading before the
start of `x` in some phase happens in a phase which has not started later for `x`. -/
structure Sweep (step : X × Fin m ≃ Fin K) (start : X → Fin m → ℕ) : Prop where
  before : ∀ x u, start x u ≤ (step (x,u)).val
  order : ∀ x u y t, (step (x,u)).val < start y t → start x u ≤ start y u

/-- The rows of the frozen matrices at the steps. -/
def rowsOf (step : X × Fin m ≃ Fin K) (w : Fin K → ℝ) (T : Fin m → Matrix (X × Z) C ℝ) :
    Matrix (Fin K × Z) C ℝ :=
  Matrix.of fun p c => w p.1 * T (step.symm p.1).2 ((step.symm p.1).1,p.2) c

omit [Fintype C] [DecidableEq C] in
theorem rowsOf_gram (step : X × Fin m ≃ Fin K) (w : Fin K → ℝ) (T : Fin m → Matrix (X × Z) C ℝ) :
    (rowsOf step w T)ᵀ * rowsOf step w T = ∑ u, (Matrix.of fun (p : X × Z) c =>
      w (step (p.1,u)) * T u p c)ᵀ * Matrix.of fun (p : X × Z) c => w (step (p.1,u)) * T u p c := by
  refine Matrix.ext fun c c' => ?_
  rw [Matrix.sum_apply]
  simp only [Matrix.mul_apply, transpose_apply, rowsOf, of_apply, Fintype.sum_prod_type]
  rw [← Equiv.sum_comp step, Fintype.sum_prod_type, sum_comm]
  simp only [Equiv.symm_apply_apply]

/-- The weights with the square `λ / m` average the squares of the frozen norms. -/
theorem norm_rowsOf_sq (step : X × Fin m ≃ Fin K) {w : Fin K → ℝ} {l : ℝ} (hl : 0 ≤ l)
    (hw : ∀ k, w k ^ 2 ≤ l / m) (T : Fin m → Matrix (X × Z) C ℝ) :
    norm 4 (rowsOf step w T) ^ 2 ≤ l * ((∑ u, norm 4 (T u) ^ 2) / m) := by
  classical
  have h4 {r : Type} [Fintype r] (M : Matrix r C ℝ) : norm 4 M ^ 2 = norm 2 (Mᵀ * M) := by
    rw [norm_transpose_mul_self (by norm_num)]; norm_num
  have h1 (u : Fin m) : norm 4 (Matrix.of fun (p : X × Z) c => w (step (p.1,u)) * T u p c) ^ 2 ≤
      l / m * norm 4 (T u) ^ 2 := by
    have h2 : (Matrix.of fun (p : X × Z) c => w (step (p.1,u)) * T u p c) =
        (diagonal fun p : X × Z => w (step (p.1,u))) * T u := by
      refine Matrix.ext fun p c => ?_
      rw [diagonal_mul, of_apply]
    have h3 : top (diagonal fun p : X × Z => w (step (p.1,u))) ≤ √(l/m) := by
      rw [top_le_iff (Real.sqrt_nonneg _), below_iff (posSemidef_transpose_mul _).isHermitian
        (by rw [IsHermitian, conjTranspose_smul, conjTranspose_one, star_trivial])]
      intro x
      rw [dot_transpose_mul, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul,
        Real.sq_sqrt (by positivity)]
      simp only [dotProduct, mulVec_diagonal, mul_sum]
      refine sum_le_sum fun p _ => ?_
      have h5 := mul_le_mul_of_nonneg_right (hw (step (p.1,u))) (mul_self_nonneg (x p))
      calc _ = w (step (p.1,u))^2 * (x p * x p) := by ring
        _ ≤ _ := h5
    rw [h2]
    have h5 := (norm_mul_le_top (p := 4) (by norm_num) (diagonal fun p : X × Z =>
      w (step (p.1,u))) (T u)).trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg 4 (T u)))
    refine (pow_le_pow_left₀ (norm_nonneg 4 _) h5 2).trans_eq ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  rw [h4, rowsOf_gram]
  refine (Schatten.norm_sum_le (by norm_num) univ _).trans ?_
  simp only [← h4]
  refine (sum_le_sum fun u _ => h1 u).trans (le_of_eq ?_)
  rw [← mul_sum]
  ring

/-- The rows of a kernel at the steps before the times `stop` of the columns and before `τ`. -/
def rowsAt (step : X × Fin m ≃ Fin K) (w : Fin K → ℝ) (κ : ℕ → Matrix (X × Z) C ℝ) (stop : C → ℕ)
    (alive : Fin K × Z → Prop) [DecidablePred alive] : Matrix (Fin K × Z) C ℝ :=
  Matrix.of fun p c => if p.1.val < stop c ∧ alive p then
    w p.1 * κ p.1.val ((step.symm p.1).1,p.2) c else 0

/-- The kernels at the start of the phase of the step. -/
def rowsStart (step : X × Fin m ≃ Fin K) (start : X → Fin m → ℕ) (w : Fin K → ℝ)
    (κ : ℕ → Matrix (X × Z) C ℝ) (stop : C → ℕ) (alive : Fin K × Z → Prop) [DecidablePred alive] :
    Matrix (Fin K × Z) C ℝ :=
  rowsAt step w (fun k => Matrix.of fun q c => if h : k < K then
    κ (start (step.symm ⟨k,h⟩).1 (step.symm ⟨k,h⟩).2) q c else 0) stop alive

/-- The rows of a kernel are a truncation of the frozen matrices, up to the change of the kernel
since the start of the phase. The hypothesis says that the frozen matrix has the value at the start
of the phase where the row is not cut off. -/
theorem norm_rowsAt_le (step : X × Fin m ≃ Fin K) (start : X → Fin m → ℕ) {w : Fin K → ℝ} {l : ℝ}
    (hl : 0 ≤ l) (hw : ∀ k, w k ^ 2 ≤ l / m) (κ : ℕ → Matrix (X × Z) C ℝ) (stop : C → ℕ)
    (alive : Fin K × Z → Prop) [DecidablePred alive] (T : Fin m → Matrix (X × Z) C ℝ)
    (hT : ∀ x u z c, (step (x,u)).val < stop c → alive (step (x,u),z) →
      T u (x,z) c = κ (start x u) (x,z) c) :
    norm 4 (rowsAt step w κ stop alive) ≤ √2 * √(l * ((∑ u, norm 4 (T u) ^ 2) / m)) +
      norm 2 (rowsAt step w κ stop alive - rowsStart step start w κ stop alive) := by
  classical
  let g : Fin K × Z → ℝ := fun p => if alive p then 1 else 0
  have h1 : rowsStart step start w κ stop alive = (diagonal g) *
      mask (fun (p : Fin K × Z) c => p.1.val < stop c) (rowsOf step w T) := by
    refine Matrix.ext fun p c => ?_
    rw [diagonal_mul]
    obtain ⟨k,z⟩ := p
    obtain ⟨⟨x,u⟩,rfl⟩ := step.surjective k
    by_cases h2 : (step (x,u)).val < stop c
    · rw [mask_of_pos (r := fun (p : Fin K × Z) c => p.1.val < stop c) _ h2]
      by_cases h3 : alive (step (x,u),z)
      · simp only [rowsStart, rowsAt, of_apply, h2, h3, and_self, ite_true, g, one_mul, rowsOf,
          Fin.isLt, dite_true, Fin.eta, Equiv.symm_apply_apply]
        rw [hT x u z c h2 h3]
      · simp only [rowsStart, rowsAt, of_apply, h3, and_false, ite_false, g, zero_mul]
    · rw [mask_of_neg (r := fun (p : Fin K × Z) c => p.1.val < stop c) _ h2]
      simp only [rowsStart, rowsAt, of_apply, h2, false_and, ite_false, mul_zero]
  have hg : top (diagonal g) ≤ 1 := by
    rw [top_le_iff zero_le_one, below_iff (posSemidef_transpose_mul _).isHermitian
      (by rw [IsHermitian, conjTranspose_smul, conjTranspose_one, star_trivial])]
    intro x
    rw [dot_transpose_mul, smul_mulVec, one_mulVec, dotProduct_smul, one_pow, one_smul]
    simp only [dotProduct, mulVec_diagonal]
    refine sum_le_sum fun p _ => ?_
    simp only [g]
    split_ifs
    · rw [one_mul]
    · rw [zero_mul, mul_zero]; exact mul_self_nonneg _
  have h2 : norm 4 (rowsStart step start w κ stop alive) ≤
      √2 * √(l * ((∑ u, norm 4 (T u) ^ 2) / m)) := by
    rw [h1]
    refine (norm_mul_le_top (p := 4) (by norm_num) _ _).trans ?_
    refine (mul_le_of_le_one_left (norm_nonneg 4 _) hg).trans ?_
    have hr : Nested fun (p : Fin K × Z) (c : C) => p.1.val < stop c := by
      intro p p' c c' h h'
      by_contra! h3
      exact absurd (h.trans_le (h3.2.trans h'.le)) (not_lt.mpr h3.1 |> fun h4 => by omega)
    refine (norm_four_mask_le hr _).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    exact Real.le_sqrt_of_sq_le (norm_rowsOf_sq step hl hw T)
  have h3 := norm_four_le_two (rowsAt step w κ stop alive - rowsStart step start w κ stop alive)
  have h4 := Schatten.norm_add_le (p := 4) (by norm_num) (rowsStart step start w κ stop alive)
    (rowsAt step w κ stop alive - rowsStart step start w κ stop alive)
  rw [add_sub_cancel] at h4
  exact h4.trans (add_le_add h2 h3)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low
end
