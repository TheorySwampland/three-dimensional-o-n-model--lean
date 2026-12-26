module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Create.Block
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FieldSimp

/-! A weighted refinement of a finite family by another finite family with the same labels.
At zero mass the entire fiber is zero. The transpose gathers a refined family, possibly missing
some orders. See positive/insert.md, the independent endpoints in the section on symmetry. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift

open Matrix Finset Schatten

variable {A B C X : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq X]
  {p : A → X} {q : B → X} {u : A → ℝ} {v : B → ℝ}

/-- The lift to the finer indices, with weights divided by the original weight. -/
def spread (p : A → X) (q : B → X) (u : A → ℝ) (v : B → ℝ) : Matrix B A ℝ :=
  Matrix.of fun b a => if q b = p a then v b / u a else 0

omit [Fintype A] [DecidableEq A] in
theorem spread_sq_le (h : ∀ a, ∑ b with q b = p a, v b ^ 2 ≤ u a ^ 2) (a : A) :
    ∑ b, spread p q u v b a ^ 2 ≤ 1 := by
  have h1 : ∑ b, spread p q u v b a ^ 2 = (∑ b with q b = p a, v b ^ 2) / u a ^ 2 := by
    rw [sum_div, sum_filter]
    exact sum_congr rfl fun b _ => by simp [spread, ite_pow, div_pow]
  rw [h1]
  exact div_le_one_of_le₀ (h a) (sq_nonneg _)

/-- The lift is a contraction. -/
theorem top_spread (hp : Function.Injective p)
    (h : ∀ a, ∑ b with q b = p a, v b ^ 2 ≤ u a ^ 2) : top (spread p q u v) ≤ 1 := by
  refine top_le_of_form zero_le_one _ fun x => ?_
  have h1 (b : B) : (spread p q u v *ᵥ x) b ^ 2 =
      ∑ a, spread p q u v b a ^ 2 * x a ^ 2 := by
    by_cases he : ∃ a, q b = p a
    · obtain ⟨a,ha⟩ := he
      have h2 (i : A) (hi : i ≠ a) : spread p q u v b i = 0 :=
        ite_eq_right fun h3 => hi (hp (h3.symm.trans ha))
      rw [mulVec, dotProduct, sum_eq_single_of_mem a (mem_univ _)
        (fun i _ hi => by rw [h2 i hi, zero_mul]), sum_eq_single_of_mem a (mem_univ _)
          (fun i _ hi => by rw [h2 i hi, zero_pow two_ne_zero, zero_mul]), mul_pow]
    · push Not at he
      simp [mulVec, dotProduct, spread, he]
  simp only [dotProduct, one_pow, one_mul, ← sq, h1]
  rw [sum_comm]
  exact sum_le_sum fun a _ => by
    rw [← sum_mul]
    exact mul_le_of_le_one_left (sq_nonneg _) (spread_sq_le h a)

omit [DecidableEq A] in
/-- Lifting rows to more indices with the same label. -/
theorem spread_mul (hp : Function.Injective p) (hq : ∀ b, ∃ a, q b = p a)
    (h : ∀ a, ∑ b with q b = p a, v b ^ 2 ≤ u a ^ 2) (F : X → C → ℝ) :
    spread p q u v * Matrix.of (fun a c => u a * F (p a) c) =
      Matrix.of (fun b c => v b * F (q b) c) := by
  ext b c
  obtain ⟨a,ha⟩ := hq b
  rw [Matrix.mul_apply, sum_eq_single_of_mem a (mem_univ _), of_apply, of_apply, spread, of_apply,
    ite_eq_left ha, ha]
  · by_cases hu : u a = 0
    · have h1 := single_le_sum (f := fun b => v b ^ 2) (fun _ _ => sq_nonneg _)
        (mem_filter.mpr ⟨mem_univ b,ha⟩ : b ∈ univ.filter fun i => q i = p a)
      have h2 : v b = 0 := by nlinarith [h1.trans (h a)]
      simp [h2]
    · field_simp
  · intro i _ hi
    rw [spread, of_apply, ite_eq_right (fun h1 => hi (hp (h1.symm.trans ha))), zero_mul]

omit [Fintype A] [DecidableEq A] in
/-- Gathering is exact on the rows whose weight has been accounted for in full. -/
theorem gather_mul (F : X → C → ℝ)
    (h : ∀ a, (∑ b with q b = p a, v b ^ 2) = u a ^ 2 ∨
      ((∑ b with q b = p a, v b ^ 2) = 0 ∧ ∀ c, F (p a) c = 0)) :
    (spread p q u v)ᵀ * Matrix.of (fun b c => v b * F (q b) c) =
      Matrix.of (fun a c => u a * F (p a) c) := by
  ext a c
  have h1 : ((spread p q u v)ᵀ * Matrix.of (fun b c => v b * F (q b) c)) a c =
      (∑ b with q b = p a, v b ^ 2) / u a * F (p a) c := by
    rw [Matrix.mul_apply, sum_div, sum_mul, sum_filter]
    refine sum_congr rfl fun b _ => ?_
    simp only [transpose_apply, spread, of_apply]
    split_ifs with h2
    · rw [h2]; ring
    · rw [zero_mul]
  rw [h1, of_apply]
  rcases h a with h2 | ⟨_,h2⟩
  · rw [h2]
    by_cases hu : u a = 0
    · simp [hu]
    · field_simp
  · rw [h2, mul_zero, mul_zero]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift
end
