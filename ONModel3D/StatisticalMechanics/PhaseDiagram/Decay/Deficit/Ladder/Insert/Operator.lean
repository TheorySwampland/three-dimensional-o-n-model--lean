module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert.Price
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert.Mark
import Mathlib.Algebra.Order.Star.Real

/-! Multiplication by a low table is a bounded operator on the weighted tables of all
orders, if the table has a small square norm on windows. This is the insertion without observation
rows, positive/insert.md (4), used for the exact step of the drift. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert

open Matrix Finset Schatten

/-- The Euclidean length of a function on a finite type. -/
def length {W : Type} [Fintype W] (f : W → ℝ) : ℝ := √(∑ w, f w ^ 2)

theorem norm_column {W : Type} [Fintype W] (f : W → ℝ) :
    norm 4 (Matrix.of fun (w : W) (_ : Unit) => f w) = length f := by
  have h0 : 0 ≤ ∑ w, f w ^ 2 := sum_nonneg fun w _ => sq_nonneg _
  refine (pow_left_inj₀ (norm_nonneg 4 _) (Real.sqrt_nonneg _) (n := 4) (by norm_num)).mp ?_
  rw [norm_four_pow, show 4 = 2*2 from rfl, pow_mul (√_), Real.sq_sqrt h0]
  simp only [univ_unique, sum_singleton, Matrix.mul_apply, transpose_apply, of_apply, sq]

/-- The multiplication by the low table `κ` with the choices `P` of the new slots. -/
def multiply {V : Type} {b n : ℕ} (Λ : Scale V) (P : ∀ k, Pick b k → Prop)
    [∀ k, DecidablePred (P k)] (κ : (Fin b → V) → ℝ) (f : Old V n → ℝ) (z : Full V b n) : ℝ :=
  ∑ S : Pick b z.1.val, if P z.1.val S then
    Λ.coef z.2 S * (κ (S.split z.2).1 * f ⟨z.1,(S.split z.2).2⟩) else 0

/-- A low table as a matrix with one row. -/
def oneRow {V : Type} {b : ℕ} (κ : (Fin b → V) → ℝ) : Matrix Unit (Fin b → V) ℝ :=
  Matrix.of fun _ x => κ x

/-- Multiplication by a low table is bounded on the symmetric tables of all orders. -/
theorem multiply_bound {A : ℝ} (hA : 1 ≤ A) (b : ℕ) [NeZero b] : ∃ D, 0 < D ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] {Λ : Scale V} {n r₀ m : ℕ}, Λ.A = A →
      Ranks Λ b n r₀ m → ∀ (P : ∀ k, Pick b k → Prop) [∀ k, DecidablePred (P k)]
        {κ : (Fin b → V) → ℝ} {α : ℝ}, NewGain Λ r₀ m 2 (oneRow κ) α (2*(b+3)) →
          ∀ {f : Old V n → ℝ}, (∀ (k : Fin n) (y : Fin k.val → V) (c : Fin k.val),
            f ⟨k, fun i => y (Equiv.swap (target c) c i)⟩ = f ⟨k,y⟩) →
          length (multiply Λ P κ f) ≤ D * ((Λ.v^b)⁻¹ * √((r₀:ℝ)^b) * (α * length f)) := by
  classical
  obtain ⟨D,hD,h⟩ := same_new hA b
  refine ⟨D,hD,fun {V} _ _ {Λ n r₀ m} hΛ hr P _ {κ α} hκ {f} hf => ?_⟩
  let g : Unit ⊕ Old V n → ℝ := Sum.elim (fun _ => 1) f
  let F : Unit → Matrix (Unit ⊕ Old V n) (Unit ⊕ Old V n) ℝ := fun _ => vecMulVec g g
  have hpos {W : Type} [Fintype W] (g : W → ℝ) : (vecMulVec g g).PosSemidef := by
    have h1 := posSemidef_vecMulVec_self_star g
    rwa [star_trivial] at h1
  have hF : Corner F (vecMulVec f f) (1 : Matrix Unit Unit ℝ) := by
    refine ⟨fun _ => hpos g, fun _ => ?_, fun _ => ?_⟩
    · have h1 : (F ()).toBlocks₂₂ = vecMulVec f f := rfl
      rw [h1]; exact Below.refl _
    · have h1 : (F ()).toBlocks₁₁ = (1 : Matrix Unit Unit ℝ) := by
        ext i j; simp [F, g, toBlocks₁₁, vecMulVec_apply]
      rw [h1]; exact Below.refl _
  have hX : norm 4 (vecMulVec f f) ≤ length f ^ 2 := by
    have h0 : 0 ≤ ∑ w, f w ^ 2 := sum_nonneg fun w _ => sq_nonneg _
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (sq_nonneg _) ?_
    rw [norm_four_pow, length, Real.sq_sqrt h0]
    have h1 (i j : Old V n) : ((vecMulVec f f)ᵀ * vecMulVec f f) i j =
        f i * f j * ∑ w, f w ^ 2 := by
      simp only [Matrix.mul_apply, transpose_apply, vecMulVec_apply, mul_sum]
      exact sum_congr rfl fun w _ => by ring
    simp only [h1, mul_pow]
    simp only [← sum_mul, ← mul_sum]
    exact le_of_eq (by ring)
  have hY : norm 4 (1 : Matrix Unit Unit ℝ) ≤ 1 := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) zero_le_one ?_
    rw [norm_four_pow]; simp
  have h1 := h hΛ hr P (K := oneRow κ) hF hX hY (fun _ k y c _ => by
    simpa [F, g, toBlocks₂₁, vecMulVec_apply] using hf k y c) hκ
  have h2 : (observed (insertion Λ P (sameTable (oneRow κ) fun o => (F o).toBlocks₂₁))) =
      (Matrix.of fun (z : Full V b n) (_ : Unit) => multiply Λ P κ f z).submatrix
        (Equiv.punitProd _) id := by
    refine Matrix.ext fun q c => ?_
    simp only [observed, of_apply, insertion, sameTable, oneRow, multiply, submatrix_apply]
    refine sum_congr rfl fun S _ => ?_
    simp only [F, g, toBlocks₂₁, vecMulVec_apply, of_apply, Sum.elim_inl, Sum.elim_inr, mul_one]
    rfl
  rw [h2, norm_rows, norm_column, mul_one, Real.sqrt_sq (show 0 ≤ length f from Real.sqrt_nonneg _)] at h1
  exact h1

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert
end
