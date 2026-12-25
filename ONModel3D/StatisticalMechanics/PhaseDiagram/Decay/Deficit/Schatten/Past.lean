module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Dominate.Minimax
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Deduction
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Cost
import Mathlib.Algebra.Order.Star.Real

/-! One matrix dominates all compressions of a positive matrix to the past, the first
half of positive/dominance.md (5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten

open Matrix Finset

variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] {q K : ℝ}

/-- The projection onto the rows up to a time. -/
def past (t : m → ℕ) (s : ℕ) : Matrix m m ℝ := diagonal fun x => if t x ≤ s then 1 else 0

omit [Fintype n] [DecidableEq n] in
theorem early_eq (t : m → ℕ) (s : ℕ) (V : Matrix m n ℝ) : early t s V = past t s * V := by
  refine Matrix.ext fun x i => ?_
  rw [past, diagonal_mul, early, of_apply, ite_mul, one_mul, zero_mul]

omit [Fintype m] in
theorem past_transpose (t : m → ℕ) (s : ℕ) : (past t s)ᵀ = past t s := diagonal_transpose _

theorem past_mul_past (t : m → ℕ) (s : ℕ) : past t s * past t s = past t s := by
  rw [past, diagonal_mul_diagonal]
  congr 1
  funext x
  split_ifs <;> norm_num

/-- The trivial tree. -/
def Tree.point : Tree Unit where
  weight _ := 1
  pos _ := one_pos
  total := by simp
  same _ _ _ := True
  equiv _ := ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩
  anti _ _ _ _ := trivial

theorem Tree.point_mean (X : Unit → ℝ) : Tree.point.mean X = X () := by
  simp [Tree.mean, Tree.point]

theorem Tree.point_mixed {p : ℝ} (hp : 0 < p) (X : Unit → Matrix n n ℝ) :
    Tree.point.mixed p q X = norm q (X ()) := by
  rw [Tree.mixed, Tree.moment, Tree.point_mean, abs_of_nonneg (norm_nonneg q _), one_div,
    Real.rpow_rpow_inv (norm_nonneg q _) hp.ne']

/-- The compressions to the past of a family of positive matrices. -/
theorem norm_sum_past_le (hq : 1 ≤ q) (hK : Triangular (2*q) K) (t : m → ℕ) (S : ℕ)
    {X : ℕ → Matrix m m ℝ} (hX : ∀ s, (X s).PosSemidef) :
    norm q (∑ s ∈ range S, past t s * X s * past t s) ≤ K^2 * norm q (∑ s ∈ range S, X s) := by
  choose W hW hW' using fun s => exists_root (hX s)
  have h1 : (stack S W)ᵀ * stack S W = ∑ s ∈ range S, X s := by
    rw [stack_mul]
    exact sum_congr rfl fun s _ => by rw [posSemidef_transpose (hW s), hW']
  have h2 : (stack S fun s => W s * past t s)ᵀ * (stack S fun s => W s * past t s) =
      ∑ s ∈ range S, past t s * X s * past t s := by
    rw [stack_mul]
    refine sum_congr rfl fun s _ => ?_
    rw [transpose_mul, past_transpose, posSemidef_transpose (hW s), Matrix.mul_assoc,
      ← Matrix.mul_assoc (W s), hW', Matrix.mul_assoc]
  have h3 : (stack S fun s => W s * past t s) =
      mask (fun (z : Fin S × m) x => t x ≤ (z.1:ℕ)) (stack S W) := by
    refine Matrix.ext fun z x => ?_
    by_cases h : t x ≤ (z.1:ℕ)
    · rw [mask_of_pos (r := fun (z : Fin S × m) x => t x ≤ (z.1:ℕ)) _ h]
      simp only [stack, of_apply, past, mul_diagonal, h, ite_true, mul_one]
    · rw [mask_of_neg (r := fun (z : Fin S × m) x => t x ≤ (z.1:ℕ)) _ h]
      simp only [stack, of_apply, past, mul_diagonal, h, ite_false, mul_zero]
  rw [← h1, ← h2, norm_transpose_mul_self hq, norm_transpose_mul_self hq, h3, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _ _) (hK.2 (nested_le _ _) _) 2

/-- One matrix dominates all compressions to the past. -/
theorem exists_past (hq : 1 < q) : ∃ K, 0 < K ∧ ∀ {m : Type} [Fintype m] [DecidableEq m]
    (t : m → ℕ) {U : Matrix m m ℝ} (_ : U.PosSemidef), ∃ D : Matrix m m ℝ, D.PosSemidef ∧
      norm q D ≤ K * norm q U ∧ ∀ s, Below (past t s * U * past t s) D := by
  have h := Real.HolderConjugate.conjExponent hq
  set q' := q.conjExponent
  obtain ⟨K,hK⟩ := exists_triangular_of_two_le (p := 2*q') (by linarith [h.symm.lt])
  refine ⟨2*(K^2+1), by positivity, fun {m} _ _ t {U} hU => ?_⟩
  have hU0 := norm_nonneg q U
  rcases hU0.eq_or_lt with h0 | h0
  · refine ⟨0, PosSemidef.zero, ?_, fun s => ?_⟩
    · rw [norm_zero hq, ← h0, mul_zero]
    · rw [eq_zero_of_norm hq.le h0.symm, Matrix.mul_zero, Matrix.zero_mul]
      exact Below.refl 0
  have hp : (2:ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  let S := univ.sup t + 1
  have hs (s : ℕ) : ∃ i : Fin S, past t s = past t i := by
    refine ⟨⟨min s (univ.sup t), Nat.lt_succ_of_le (min_le_right _ _)⟩, ?_⟩
    have h1 (x : m) : t x ≤ s ↔ t x ≤ min s (univ.sup t) := by
      rw [le_min_iff, and_iff_left (le_sup (f := t) (mem_univ x))]
    simp only [past, h1]
  have hP (s : ℕ) : (past t s * U * past t s).PosSemidef := by
    have h1 := Below.conj (below_zero hU) (past t s)
    rwa [past_transpose, Matrix.mul_zero, Matrix.zero_mul, Below, sub_zero] at h1
  have key (X : Fin S → Unit → Matrix m m ℝ) (hX : ∀ i ω, (X i ω).PosSemidef) :
      Tree.point.mean (fun ω => ∑ i : Fin S, trace (past t i * U * past t i * X i ω)) ≤
        (K^2+1) * norm q U * Tree.point.mixed 2 q' fun ω => ∑ i, X i ω := by
    rw [Tree.point_mean, Tree.point_mixed two_pos]
    let X' : ℕ → Matrix m m ℝ := fun s => if hs : s < S then X ⟨s,hs⟩ () else 0
    have hX' (s : ℕ) : (X' s).PosSemidef := by
      simp only [X']
      split_ifs with hs
      · exact hX _ ()
      · exact PosSemidef.zero
    have hXX (s : Fin S) : X' s = X s () := by simp only [X', s.isLt, dite_true]
    have h1 : ∑ i : Fin S, trace (past t i * U * past t i * X i ()) =
        trace (Uᵀ * ∑ s ∈ range S, past t s * X' s * past t s) := by
      rw [sum_range, Matrix.mul_sum, trace_sum, posSemidef_transpose hU]
      refine sum_congr rfl fun i _ => ?_
      rw [hXX, Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
    rw [h1]
    refine (le_abs_self _).trans ((abs_trace_le h _ _).trans ?_)
    rw [mul_comm (K^2+1), mul_assoc]
    refine mul_le_mul_of_nonneg_left ((norm_sum_past_le h.symm.lt.le hK t S hX').trans ?_) hU0
    simp only [sum_range, hXX]
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg q' _)
  obtain ⟨C,hC,h1,h2⟩ := exists_dominating (ι := Fin S) Tree.point hp h
    (K := (K^2+1) * norm q U) (L := 2*(K^2+1)*norm q U)
    (by nlinarith [mul_pos (show 0 < K^2+1 by positivity) h0]) (by positivity)
    (F := fun i _ => past t i * U * past t i) (fun i _ => (hP i).isHermitian) key
  refine ⟨C (), hC (), ?_, fun s => ?_⟩
  · rw [Tree.point_mixed two_pos] at h1; exact h1.le
  · obtain ⟨i,hi⟩ := hs s
    rw [hi]; exact h2 i ()

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten
end
