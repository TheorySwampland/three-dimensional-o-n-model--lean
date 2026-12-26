module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response.Tilt.Definition
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Laplace

/-! Expand both signed and absolute vertical interactions in the algebra
of continuous functions. The two expansions have the same nonnegative
coefficients. A negative field creates two sine labels in the signed
table and two cosine labels in the positive table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response.Tilt

open Endpoint.Fold (first second continuous_first continuous_second)

variable {I : Type}

def mark (b : Bool) (X : List I) : C(Sample I,ℝ) :=
  if b then ⟨_, (Endpoint.Fold.continuous_word X).comp (continuous_first 1)⟩
  else ⟨_, (Endpoint.Fold.continuous_word X).comp (continuous_second 1)⟩

private theorem mark_nil (b : Bool) : mark b ([] : List I) = 1 := by
  cases b <;> rfl

private theorem mark_append (b : Bool) (X Y : List I) :
    mark b (X ++ Y) = mark b X * mark b Y := by
  ext z
  cases b <;> simp [mark,Function.comp_def,Endpoint.Fold.word]

variable [Fintype I]

def action (v : I → ℝ) : C(Sample I,ℝ) :=
  ∑ i, (4 * |v i|) • (if 0 ≤ v i then mark true [i,i] else mark false [i,i])

private theorem expand (A : C(Sample I,ℝ) →L[ℝ] ℝ) (W : C(Sample I,ℝ))
    (v : I → ℝ) (n : ℕ) :
    A (W * action v ^ (n + 1)) =
      ∑ i, 4 * |v i| * A (W * (if 0 ≤ v i then mark true [i,i] else mark false [i,i]) *
        action v ^ n) := by
  rw [pow_succ',← mul_assoc]
  unfold action
  rw [Finset.mul_sum,Finset.sum_mul,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm,smul_mul_assoc,map_smul,smul_eq_mul]

variable (A B : C(Sample I,ℝ) →L[ℝ] ℝ)
    (h : ∀ X Y, 0 ≤ A (mark true X * mark false Y) + B (mark true X * mark true Y))
    (v : I → ℝ)

include h in
private theorem compare_pow (n : ℕ) (X Y : List I) :
    0 ≤ A (mark true X * mark false Y * action v ^ n) +
      B (mark true X * mark true Y * action |v| ^ n) := by
  induction n generalizing X Y with
  | zero =>
    rw [pow_zero,pow_zero,mul_one,mul_one]
    exact h X Y
  | succ n ih =>
    rw [expand,expand,← Finset.sum_add_distrib]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [Pi.abs_apply,abs_abs,ite_eq_left (abs_nonneg _),← mul_add]
    refine mul_nonneg (by positivity) ?_
    by_cases hi : 0 ≤ v i
    · rw [ite_eq_left hi,mul_right_comm (mark true X) (mark false Y),
        mul_right_comm (mark true X) (mark true Y),← mark_append true X [i,i]]
      exact ih _ _
    · rw [ite_eq_right hi,mul_assoc (mark true X) (mark false Y),
        mul_assoc (mark true X) (mark true Y),← mark_append false Y [i,i],← mark_append true Y [i,i]]
      exact ih _ _

include h in
theorem compare_exp : 0 ≤ A (NormedSpace.exp (action v)) + B (NormedSpace.exp (action |v|)) := by
  have hs := (A.hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (action v))).add
    (B.hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (action |v|)))
  have hn (n : ℕ) :
      0 ≤ A (((n.factorial : ℝ)⁻¹) • action v ^ n) + B (((n.factorial : ℝ)⁻¹) • action |v| ^ n) := by
    rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,← mul_add]
    refine mul_nonneg (by positivity) ?_
    simpa only [mark_nil,one_mul] using compare_pow A B h v n [] []
  exact (hn 0).trans (le_hasSum hs 0 fun n _ => hn n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response.Tilt
end
