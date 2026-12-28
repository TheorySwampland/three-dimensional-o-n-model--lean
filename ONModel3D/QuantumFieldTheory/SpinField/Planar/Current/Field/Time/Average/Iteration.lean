module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Average.Grid
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Iterate the positive-functional grid estimate uniformly over subcells. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Average

open NonGaussian NonGaussian.Encounter NonGaussian.Relative MeasureTheory

variable {V : Type} {P : Site → V} {μ : Trail.Weight V →ₗ[ℝ] ℝ}
    {A : Finset Site} {m n j i : ℕ} {t o : Site}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {ρ C Z : ℝ}

private theorem segment (hν : IsFreeBoundaryState betaChi ν) (hr : Ratio ν ρ m n j 1 C)
    (hZ : 0 ≤ Z) (hm : 0 < m) (i : ℕ) :
    penalty m * (((2:ℝ)^n)^3 * (C * Z * duration ν ρ i ^ m)) +
      4^m * (Z * duration ν ρ (n+i) ^ m) ≤ C * Z * duration ν ρ (n+i) ^ m := by
  have he := mul_le_mul_of_nonneg_right (hr.large i)
    (show 0 ≤ Z * ((2:ℝ)^(n+i))^3 by positivity)
  have hu : (1:ℝ) ≤ m := by exact_mod_cast hm
  have ht := pow_nonneg (duration_pos hν ρ (n+i)).le m
  have hd := mul_le_mul_of_nonneg_right hu (show 0 ≤ (4:ℝ)^m * Z * duration ν ρ (n+i)^m by
    exact mul_nonneg (by positivity) ht)
  rw [← scale_mul,← scale_mul ν ρ m (n+i)]
  rw [← scale_mul] at hd
  rw [pow_add,mul_pow] at hd he ⊢
  linarith only [he,hd]

theorem iterate (hν : IsFreeBoundaryState betaChi ν) (hr : Ratio ν ρ m n j 1 C)
    (hμ : Monotone μ) (hZ : 0 ≤ Z) (hm : 0 < m) (hn : 1 ≤ n)
    (hs : ∀ x ∈ A, μ (Trail.time (P x)) ≤ Z)
    (ha : ∀ l ≥ j, ∀ b, block b (n+(l+1)) ⊆ A →
      spaced μ P (block b (n+(l+1))) m (2^l) t ≤ Z * duration ν ρ (n+(l+1))^m)
    (hb : block o i ⊆ A) :
    moment μ P (block o i) m ≤ C * Z * duration ν ρ i ^ m := by
  induction i using Nat.strong_induction_on generalizing o with
  | ind i ih =>
    by_cases hi : i ≤ n+j
    · have hu := bottom hμ hm (block o i) P
      have hl := Finset.sum_le_sum (s := block o i) fun x hx => hs x (hb hx)
      rw [Finset.sum_const,nsmul_eq_mul,block_card] at hl
      rw [block_card,moment_one] at hu
      refine hu.trans ((mul_le_mul_of_nonneg_left hl (by positivity)).trans
        ((mul_le_mul_of_nonneg_right (hr.small i hi) (by positivity)).trans_eq ?_))
      rw [← scale_mul]
      ring
    obtain ⟨l,hl⟩ : ∃ l, i = n+(l+1) := ⟨i-n-1,by omega⟩
    subst i
    have he : block o (n+(l+1)) = cube o (2^n*(2*2^l)) := by rw [block,pow_add,pow_succ']
    have hc := ha l (by omega) o hb
    have h₁ : 1 ≤ 2^n := Nat.one_le_pow _ _ (by decide)
    have h₂ : 1 ≤ 2^l := Nat.one_le_pow _ _ (by decide)
    rw [he] at hc hb ⊢
    refine (split_time hμ h₁ h₂ hm o t P).trans (le_trans ?_ (segment hν hr hZ hm (l+1)))
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by unfold penalty; positivity))
      (mul_le_mul_of_nonneg_left hc (by positivity))
    have hg (u : Fin 3 → Fin (2^n)) :
        moment μ P (cell o (2*2^l) u) m ≤ C * Z * duration ν ρ (l+1) ^ m := by
      have hu : cell o (2*2^l) u = block (child o (2*2^l) u) (l+1) := by
        rw [block,pow_succ']; rfl
      rw [hu]
      exact ih (l+1) (by omega) (by rw [← hu]; exact (child_cube_subset _ _ _).trans hb)
    refine (Finset.sum_le_sum fun u _ => hg u).trans_eq ?_
    simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Average
