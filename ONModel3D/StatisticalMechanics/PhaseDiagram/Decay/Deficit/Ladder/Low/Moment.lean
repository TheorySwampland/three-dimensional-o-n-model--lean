module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low.Square
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Noise
import Mathlib.Algebra.Order.Star.Real

/-! The moments of the martingale part of the frozen second cumulants, by the matrix
square function, and the square norm of the cubic part of the third cumulants. slow/triangle.md (4),
positive/single.md, the section on the second and the third order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low

open Matrix Finset Schatten

variable {V : Type} [Fintype V] [DecidableEq V] {K : ℕ}

omit [Fintype V] [DecidableEq V] in
theorem keep_sum {R C ι : Type} (P : R → C → Prop) (I : Finset ι) (M : ι → Matrix R C ℝ) :
    keep P (∑ i ∈ I, M i) = ∑ i ∈ I, keep P (M i) := by
  refine Matrix.ext fun x y => ?_
  rw [Matrix.sum_apply]
  simp only [keep, of_apply, Matrix.sum_apply]
  split_ifs
  · rfl
  · rw [sum_const_zero]

omit [Fintype V] [DecidableEq V] in
theorem keep_smul {R C : Type} (P : R → C → Prop) (a : ℝ) (M : Matrix R C ℝ) :
    keep P (a • M) = a • keep P M := by
  refine Matrix.ext fun x y => ?_
  simp only [keep, of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- The squares of the coefficients of the noise are paid by the rows of the square function. -/
theorem square_le_rows (F : Flow V K) (s : V → ℕ) (P : V → V → Prop) {c e : Fin K → ℝ}
    (hθ : ∀ k, F.θ k = e k * c k) (he : ∀ k, 1/4 ≤ e k ^ 2) :
    norm 2 (∑ k, (keep P (c k • coefTwo F s k))ᵀ * keep P (c k • coefTwo F s k)) ≤
      4 * norm 4 (keep (fun p y => P p.2 y) (rowsTwo F s)) ^ 2 := by
  have h1 : norm 4 (keep (fun p y => P p.2 y) (rowsTwo F s)) ^ 2 =
      norm 2 (∑ k, F.θ k^2 • ((keep P (coefTwo F s k))ᵀ * keep P (coefTwo F s k))) := by
    rw [← rowsTwo_gram, norm_transpose_mul_self (by norm_num)]; norm_num
  have h2 := Schatten.norm_smul (p := 2) (by norm_num) 4
    (∑ k, F.θ k^2 • ((keep P (coefTwo F s k))ᵀ * keep P (coefTwo F s k)))
  rw [abs_of_pos (by norm_num : (0:ℝ) < 4)] at h2
  rw [h1, ← h2]
  refine norm_mono (by norm_num) (posSemidef_sum _ fun k _ => posSemidef_transpose_mul _) ?_
  rw [smul_sum]
  refine Below.sum fun k _ => ?_
  rw [keep_smul, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul, hθ]
  refine (Below.refl _).smul_left (posSemidef_transpose_mul _) (mul_self_nonneg _) ?_
  rw [mul_pow]
  nlinarith [he k, sq_nonneg (c k)]

/-- The moments of the martingale part of the second cumulants, frozen at any ends of the slots
and with any restriction of the slots. -/
theorem two_moment (r : ℕ) (hr : 1 ≤ r) {κ : ℝ} (hκ : 0 < κ) : ∃ C, 0 ≤ C ∧
    ∀ {Ω V : Type} [Fintype Ω] [Fintype V] [DecidableEq V] {T : Schatten.Tree Ω}, T.Regular κ →
      ∀ {K : ℕ} {ε : ℕ → Ω → ℝ}, Row.Noise T K ε → ∀ {F : Ω → Flow V K} {c : Fin K → Ω → ℝ}
        (s : V → ℕ) (P : V → V → Prop), (∀ k ω, (F ω).θ k = ε k ω * c k ω) →
        (∀ k : Fin K, T.Known k.val fun ω => c k ω • coefTwo (F ω) s k) →
        (∀ ω k x y, (F ω).second k x y = (F ω).second k y x) →
        T.moment (4*r) (fun ω => norm 4 (keep P ((F ω).noiseTwo s))) ≤
          C * T.moment (4*r) fun ω => norm 4 (keep (fun p y => P p.2 y) (rowsTwo (F ω) s)) +
            norm 4 (keep (fun p y => P y p.2) (rowsTwo (F ω) s)) := by
  obtain ⟨C,hC,h⟩ := path_moment r hr hκ
  refine ⟨C*2, by positivity, fun {Ω V} _ _ _ {T} hT {K ε} hε {F c} s P hθ hN hs => ?_⟩
  let N : ℕ → Ω → Matrix V V ℝ := fun k ω => if hk : k < K then
    keep P (c ⟨k,hk⟩ ω • coefTwo (F ω) s ⟨k,hk⟩) else 0
  have hN' (k : Fin K) (ω : Ω) : N k ω = keep P (c k ω • coefTwo (F ω) s k) := by
    simp only [N, k.isLt, dite_true, Fin.eta]
  have h1 := h Ω T hT K ε hε V V N (fun k hk => by
    simp only [N, hk, dite_true]
    exact (hN ⟨k,hk⟩).comp (keep P))
  have h2 (ω : Ω) : keep P ((F ω).noiseTwo s) = ∑ k ∈ range K, ε k ω • N k ω := by
    have h3 : (F ω).noiseTwo s = ∑ k : Fin K, ε k ω • (c k ω • coefTwo (F ω) s k) := by
      refine Matrix.ext fun x y => ?_
      rw [Matrix.sum_apply]
      simp only [Flow.noiseTwo, of_apply, coefTwo, Matrix.smul_apply, smul_eq_mul]
      exact sum_congr rfl fun k _ => by rw [hθ]; ring
    rw [h3, keep_sum, sum_range]
    exact sum_congr rfl fun k _ => by rw [keep_smul, hN']
  simp only [h2]
  refine h1.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC
  have hr' : (0:ℝ) < 4*r := by positivity
  have h10 := T.moment_smul hr' 2 fun ω => norm 4 (keep (fun p y => P p.2 y) (rowsTwo (F ω) s)) +
    norm 4 (keep (fun p y => P y p.2) (rowsTwo (F ω) s))
  rw [abs_two] at h10
  rw [← h10]
  refine Schatten.Tree.moment_mono hr'.le fun ω => ?_
  have h4 := norm_nonneg 4 (keep (fun p y => P p.2 y) (rowsTwo (F ω) s))
  have h5 := norm_nonneg 4 (keep (fun p y => P y p.2) (rowsTwo (F ω) s))
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  have he (k : Fin K) := hε.lower k k.isLt ω
  have h6 := square_le_rows (F ω) s P (c := fun k => c k ω) (e := fun k => ε k ω) (fun k => hθ k ω) he
  have h7 := square_le_rows (F ω) s (fun x y => P y x) (c := fun k => c k ω) (e := fun k => ε k ω)
    (fun k => hθ k ω) he
  have h8 (k : Fin K) : (keep P (c k ω • coefTwo (F ω) s k))ᵀ =
      keep (fun x y => P y x) (c k ω • coefTwo (F ω) s k) := by
    refine Matrix.ext fun x y => ?_
    simp only [keep, transpose_apply, of_apply, Matrix.smul_apply, coefTwo, hs ω k y x,
      mul_comm ((F ω).on s k y)]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  simp only [sum_range, hN']
  have h9 : ∑ k : Fin K, keep P (c k ω • coefTwo (F ω) s k) *
      (keep P (c k ω • coefTwo (F ω) s k))ᵀ = ∑ k : Fin K,
        (keep (fun x y => P y x) (c k ω • coefTwo (F ω) s k))ᵀ *
          keep (fun x y => P y x) (c k ω • coefTwo (F ω) s k) :=
    sum_congr rfl fun k _ => by rw [h8, ← h8, transpose_transpose]
  rw [h9, sq_abs]
  nlinarith [mul_nonneg h4 h5]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low
end
