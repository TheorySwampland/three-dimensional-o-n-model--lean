module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.One.Dilate

/-! The common upper bound after restricting the orders independently at every step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One

open MeasureTheory Finset Matrix Ladder Endpoint Schatten
open Ladder.Insert (Scale)
open Walk (Entry)
open Report (Record)
open scoped Classical

variable {Y ι : Type} [Fintype Y] [DecidableEq Y] [Fintype ι] [DecidableEq ι]
  {t : ι → ℝ} {D : Matrix Y Y ℝ}

omit [Fintype ι] in
theorem grade_form (p : Y → ι) (D : Matrix Y Y ℝ) (i : ι) (x : Y → ℝ) :
    x ⬝ᵥ ((grade p i)ᵀ * D * grade p i) *ᵥ x =
      (grade p i *ᵥ x) ⬝ᵥ D *ᵥ (grade p i *ᵥ x) := by
  rw [← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec x,vecMul_transpose]

theorem split_grade (p : Y → ι) (x y : Y → ℝ) (t z : ι → ℝ) :
    x ⬝ᵥ (fun a => t (p a) * (z (p a) * y a)) =
      ∑ i, t i * (z i * ((grade p i *ᵥ x) ⬝ᵥ y)) := by
  refine (sum_label p (fun i a => x a * (t i * (z i * y a)))).trans ?_
  refine sum_congr rfl fun i _ => ?_
  rw [dotProduct,mul_sum,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  simp only [grade,mulVec_diagonal]
  by_cases h : p a = i <;> simp [h]
  ring

theorem grade_outer (p : Y → ι) (ht : ∀ i, 0 ≤ t i) (hs : ∑ i, t i ≤ 2)
    (z : ι → ℝ) (hz : ∀ i, |z i| ≤ 1)
    (hd : D.PosSemidef) (M : Matrix Y Unit ℝ) (h : Below (M * Mᵀ) D) :
    let W := vector fun a => t (p a) * (z (p a) * M a ())
    Below (W * Wᵀ) (grades p t D) := by
  intro W
  have hW : (W * Wᵀ).PosSemidef := by
    simpa only [transpose_transpose] using posSemidef_transpose_mul Wᵀ
  refine (below_iff hW.isHermitian (grades_pos p ht hd).isHermitian).mpr fun x => ?_
  rw [vector_form,split_grade p x (fun a => M a ()) t z,grades,smul_mulVec,dotProduct_smul,
    smul_eq_mul,sum_mulVec,dotProduct_sum]
  simp only [smul_mulVec,dotProduct_smul,smul_eq_mul,grade_form]
  refine weighted_sq ht hs _ _ fun i => ?_
  let u := grade p i *ᵥ x
  have h₁ : (u ⬝ᵥ fun a => M a ())^2 ≤ u ⬝ᵥ D *ᵥ u := by
    rw [← vector_form]
    have h₂ : vector (fun a => M a ()) = M := by ext _ c; cases c; rfl
    rw [h₂]
    exact h.le _
  rw [mul_pow]
  exact (mul_le_of_le_one_left (sq_nonneg _)
    (show z i ^ 2 ≤ 1 by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hz i))).trans h₁

theorem grade_cover {O : Type} (p : Y → ι) (ht : ∀ i, 0 ≤ t i) (hs : ∑ i, t i ≤ 2)
    (z : O → ι → ℝ) (hz : ∀ o i, |z o i| ≤ 1)
    (hd : D.PosSemidef) (M : O → Matrix Y Unit ℝ) (h : ∀ o, Below (M o * (M o)ᵀ) D) :
    Lift.Cover (fun o => vector fun a => t (p a) * (z o (p a) * M o a ()))
      (2 * √(norm 4 D)) :=
  (cover_unit _ fun o => grade_outer p ht hs (z o) (hz o) hd (M o) (h o)).mono
    (grades_le p D ht hs)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One
end
