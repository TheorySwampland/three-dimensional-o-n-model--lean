module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low.Square
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low.Direct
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

section Sum

variable {τ : Type} [Fintype τ] [DecidableEq τ] {R C : Type}

omit [Fintype V] [DecidableEq V] [Fintype τ] in
theorem direct_sum {ι : Type} (P : τ → R → C → Prop) (I : Finset ι) (M : ι → Matrix R C ℝ) :
    direct P (∑ i ∈ I, M i) = ∑ i ∈ I, direct P (M i) := by
  refine Matrix.ext fun q b => ?_
  rw [Matrix.sum_apply]
  simp only [direct_apply, keep_sum, Matrix.sum_apply]
  split_ifs
  · rfl
  · rw [sum_const_zero]

omit [Fintype V] [DecidableEq V] [Fintype τ] in
theorem direct_smul (P : τ → R → C → Prop) (a : ℝ) (M : Matrix R C ℝ) :
    direct P (a • M) = a • direct P M := by
  refine Matrix.ext fun q b => ?_
  simp only [direct_apply, keep_smul, Matrix.smul_apply, smul_eq_mul, mul_ite, mul_zero]

omit [DecidableEq V] in
/-- The squares of the rows of a direct sum. -/
theorem rowsTwo_direct (F : Flow V K) (s : V → ℕ) (P : τ → V → V → Prop) :
    (direct (fun t p y => P t p.2 y) (rowsTwo F s))ᵀ * direct (fun t p y => P t p.2 y) (rowsTwo F s) =
      ∑ k, F.θ k^2 • ((direct P (coefTwo F s k))ᵀ * direct P (coefTwo F s k)) := by
  simp only [direct]
  rw [blockDiagonal_transpose, ← blockDiagonal_mul]
  refine Matrix.ext fun q b => ?_
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, blockDiagonal_transpose, ← blockDiagonal_mul, blockDiagonal_apply,
    rowsTwo_gram, Matrix.sum_apply, smul_eq_mul, mul_ite, mul_zero]
  split_ifs
  · rfl
  · rw [sum_const_zero]

/-- The squares of the coefficients of the noise are paid by the rows of the square function. -/
theorem square_le_rows (F : Flow V K) (s : V → ℕ) (P : τ → V → V → Prop) {c e : Fin K → ℝ}
    (hθ : ∀ k, F.θ k = e k * c k) (he : ∀ k, 1/4 ≤ e k ^ 2) :
    norm 2 (∑ k, (direct P (c k • coefTwo F s k))ᵀ * direct P (c k • coefTwo F s k)) ≤
      4 * norm 4 (direct (fun t p y => P t p.2 y) (rowsTwo F s)) ^ 2 := by
  have h1 : norm 4 (direct (fun t p y => P t p.2 y) (rowsTwo F s)) ^ 2 =
      norm 2 (∑ k, F.θ k^2 • ((direct P (coefTwo F s k))ᵀ * direct P (coefTwo F s k))) := by
    rw [← rowsTwo_direct, norm_transpose_mul_self (by norm_num)]; norm_num
  have h2 := Schatten.norm_smul (p := 2) (by norm_num) 4
    (∑ k, F.θ k^2 • ((direct P (coefTwo F s k))ᵀ * direct P (coefTwo F s k)))
  rw [abs_of_pos (by norm_num : (0:ℝ) < 4)] at h2
  rw [h1, ← h2]
  refine norm_mono (by norm_num) (posSemidef_sum _ fun k _ => posSemidef_transpose_mul _) ?_
  rw [smul_sum]
  refine Below.sum fun k _ => ?_
  rw [direct_smul, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul, hθ]
  refine (Below.refl _).smul_left (posSemidef_transpose_mul _) (mul_self_nonneg _) ?_
  rw [mul_pow]
  nlinarith [he k, sq_nonneg (c k)]

end Sum

/-- The moments of the martingale part of the second cumulants, frozen at any ends of the slots,
in the direct sum of any restrictions of the slots. -/
theorem direct_moment (r : ℕ) (hr : 1 ≤ r) {κ : ℝ} (hκ : 0 < κ) : ∃ C, 0 ≤ C ∧
    ∀ {Ω V τ : Type} [Fintype Ω] [Fintype V] [DecidableEq V] [Fintype τ] [DecidableEq τ]
      {T : Schatten.Tree Ω}, T.Regular κ →
      ∀ {K : ℕ} {ε : ℕ → Ω → ℝ}, Row.Noise T K ε → ∀ {F : Ω → Flow V K} {c : Fin K → Ω → ℝ}
        (s : V → ℕ) (P : τ → V → V → Prop), (∀ k ω, (F ω).θ k = ε k ω * c k ω) →
        (∀ k : Fin K, T.Known k.val fun ω => c k ω • coefTwo (F ω) s k) →
        (∀ ω k x y, (F ω).second k x y = (F ω).second k y x) →
        T.moment (4*r) (fun ω => norm 4 (direct P ((F ω).noiseTwo s))) ≤
          C * T.moment (4*r) fun ω => norm 4 (direct (fun t p y => P t p.2 y) (rowsTwo (F ω) s)) +
            norm 4 (direct (fun t p y => P t y p.2) (rowsTwo (F ω) s)) := by
  obtain ⟨C,hC,h⟩ := path_moment r hr hκ
  refine ⟨C*2, by positivity, fun {Ω V τ} _ _ _ _ _ {T} hT {K ε} hε {F c} s P hθ hN hs => ?_⟩
  let N : ℕ → Ω → Matrix (V × τ) (V × τ) ℝ := fun k ω => if hk : k < K then
    direct P (c ⟨k,hk⟩ ω • coefTwo (F ω) s ⟨k,hk⟩) else 0
  have hN' (k : Fin K) (ω : Ω) : N k ω = direct P (c k ω • coefTwo (F ω) s k) := by
    simp only [N, k.isLt, dite_true, Fin.eta]
  have h1 := h Ω T hT K ε hε (V × τ) (V × τ) N (fun k hk => by
    simp only [N, hk, dite_true]
    exact (hN ⟨k,hk⟩).comp (direct P))
  have h2 (ω : Ω) : direct P ((F ω).noiseTwo s) = ∑ k ∈ range K, ε k ω • N k ω := by
    have h3 : (F ω).noiseTwo s = ∑ k : Fin K, ε k ω • (c k ω • coefTwo (F ω) s k) := by
      refine Matrix.ext fun x y => ?_
      rw [Matrix.sum_apply]
      simp only [Flow.noiseTwo, of_apply, coefTwo, Matrix.smul_apply, smul_eq_mul]
      exact sum_congr rfl fun k _ => by rw [hθ]; ring
    rw [h3, direct_sum, sum_range]
    exact sum_congr rfl fun k _ => by rw [direct_smul, hN']
  simp only [h2]
  refine h1.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC
  have hr' : (0:ℝ) < 4*r := by positivity
  have h10 := T.moment_smul hr' 2 fun ω =>
    norm 4 (direct (fun t p y => P t p.2 y) (rowsTwo (F ω) s)) +
      norm 4 (direct (fun t p y => P t y p.2) (rowsTwo (F ω) s))
  rw [abs_two] at h10
  rw [← h10]
  refine Schatten.Tree.moment_mono hr'.le fun ω => ?_
  have h4 := norm_nonneg 4 (direct (fun t p y => P t p.2 y) (rowsTwo (F ω) s))
  have h5 := norm_nonneg 4 (direct (fun t p y => P t y p.2) (rowsTwo (F ω) s))
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  have he (k : Fin K) := hε.lower k k.isLt ω
  have h6 := square_le_rows (F ω) s P (c := fun k => c k ω) (e := fun k => ε k ω) (fun k => hθ k ω) he
  have h7 := square_le_rows (F ω) s (fun t x y => P t y x) (c := fun k => c k ω)
    (e := fun k => ε k ω) (fun k => hθ k ω) he
  have h8 (k : Fin K) : (direct P (c k ω • coefTwo (F ω) s k))ᵀ =
      direct (fun t x y => P t y x) (c k ω • coefTwo (F ω) s k) := by
    rw [direct, direct, blockDiagonal_transpose]
    congr 1
    funext t
    refine Matrix.ext fun x y => ?_
    simp only [keep, transpose_apply, of_apply, Matrix.smul_apply, coefTwo, hs ω k y x,
      mul_comm ((F ω).on s k y)]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  simp only [sum_range, hN']
  have h9 : ∑ k : Fin K, direct P (c k ω • coefTwo (F ω) s k) *
      (direct P (c k ω • coefTwo (F ω) s k))ᵀ = ∑ k : Fin K,
        (direct (fun t x y => P t y x) (c k ω • coefTwo (F ω) s k))ᵀ *
          direct (fun t x y => P t y x) (c k ω • coefTwo (F ω) s k) :=
    sum_congr rfl fun k _ => by rw [h8, ← h8, transpose_transpose]
  rw [h9, sq_abs]
  nlinarith [mul_nonneg h4 h5]

/-- The same for one restriction of the slots. -/
theorem two_moment (r : ℕ) (hr : 1 ≤ r) {κ : ℝ} (hκ : 0 < κ) : ∃ C, 0 ≤ C ∧
    ∀ {Ω V : Type} [Fintype Ω] [Fintype V] [DecidableEq V] {T : Schatten.Tree Ω}, T.Regular κ →
      ∀ {K : ℕ} {ε : ℕ → Ω → ℝ}, Row.Noise T K ε → ∀ {F : Ω → Flow V K} {c : Fin K → Ω → ℝ}
        (s : V → ℕ) (P : V → V → Prop), (∀ k ω, (F ω).θ k = ε k ω * c k ω) →
        (∀ k : Fin K, T.Known k.val fun ω => c k ω • coefTwo (F ω) s k) →
        (∀ ω k x y, (F ω).second k x y = (F ω).second k y x) →
        T.moment (4*r) (fun ω => norm 4 (keep P ((F ω).noiseTwo s))) ≤
          C * T.moment (4*r) fun ω => norm 4 (keep (fun p y => P p.2 y) (rowsTwo (F ω) s)) +
            norm 4 (keep (fun p y => P y p.2) (rowsTwo (F ω) s)) := by
  obtain ⟨C,hC,h⟩ := direct_moment r hr hκ
  refine ⟨C, hC, fun {Ω V} _ _ _ {T} hT {K ε} hε {F c} s P hθ hN hs => ?_⟩
  have h1 := h hT hε s (fun _ : Unit => P) hθ hN hs
  simpa only [direct_unit] using h1

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low
end
