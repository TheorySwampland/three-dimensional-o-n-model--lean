module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.One.Bound

/-! The radius ratio gives a summable weight in the order. This permits bounded multipliers
which depend both on the time and on the order of the input column. -/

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

theorem factor_sum (n : ℕ) {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1/2) :
    ∑ i : Fin n, a^i.val ≤ 2 := by
  rw [Fin.sum_univ_eq_sum_range]
  have h := geom_sum_mul a n
  nlinarith [pow_nonneg ha n,show 0 ≤ ∑ i ∈ range n, a^i from sum_nonneg fun _ _ => by positivity]

/-- The projection to one grade of a column. -/
def grade (p : Y → ι) (i : ι) : Matrix Y Y ℝ :=
  diagonal fun y => if p y = i then 1 else 0

/-- A common diagonal majorant after separating the grades. -/
def grades (p : Y → ι) (t : ι → ℝ) (D : Matrix Y Y ℝ) :=
  (2:ℝ) • ∑ i, t i • ((grade p i)ᵀ * D * grade p i)

theorem grades_pos (p : Y → ι) (ht : ∀ i, 0 ≤ t i) (hd : D.PosSemidef) :
    (grades p t D).PosSemidef := by
  refine PosSemidef.smul (posSemidef_sum _ fun i _ => PosSemidef.smul ?_ (ht i)) zero_le_two
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    hd.conjTranspose_mul_mul_same (grade p i)

omit [Fintype ι] in
theorem norm_grade (p : Y → ι) (D : Matrix Y Y ℝ) (i : ι) :
    norm 4 ((grade p i)ᵀ * D * grade p i) ≤ norm 4 D := by
  have h : top (grade p i) ≤ 1 := Cap.diagonal_le fun y => by split_ifs <;> norm_num
  refine (norm_mul_top_le (by norm_num) _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _ _) h).trans ?_)
  refine (norm_mul_le_top (by norm_num) _ _).trans ?_
  rw [top_transpose]
  exact mul_le_of_le_one_left (norm_nonneg _ _) h

theorem grades_le (p : Y → ι) (D : Matrix Y Y ℝ) (ht : ∀ i, 0 ≤ t i) (hs : ∑ i, t i ≤ 2) :
    √(norm 4 (grades p t D)) ≤ 2 * √(norm 4 D) := by
  have hD := norm_nonneg 4 D
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  rw [grades,Schatten.norm_smul (p := 4) (by norm_num),abs_of_pos zero_lt_two,mul_pow,Real.sq_sqrt hD]
  have h₁ : ∑ i, norm 4 (t i • ((grade p i)ᵀ * D * grade p i)) ≤ 2 * norm 4 D := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hs hD)
    rw [sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [Schatten.norm_smul (p := 4) (by norm_num),abs_of_nonneg (ht i)]
    exact mul_le_mul_of_nonneg_left (norm_grade p D i) (ht i)
  exact (mul_le_mul_of_nonneg_left ((Schatten.norm_sum_le (p := 4) (by norm_num) _ _).trans h₁)
    zero_le_two).trans_eq (by ring)

omit [DecidableEq Y] [Fintype Y] [DecidableEq ι] in
theorem weighted_sq (ht : ∀ i, 0 ≤ t i) (hs : ∑ i, t i ≤ 2)
    (f g : ι → ℝ) (h : ∀ i, f i ^ 2 ≤ g i) :
    (∑ i, t i * f i)^2 ≤ 2 * ∑ i, t i * g i := by
  have h₁ := sum_mul_sq_le_sq_mul_sq univ (fun i => √(t i)) fun i => √(t i) * f i
  simp only [← mul_assoc,← sq,Real.sq_sqrt (ht _)] at h₁
  refine h₁.trans (mul_le_mul hs (sum_le_sum fun i _ => ?_)
    (sum_nonneg fun _ _ => sq_nonneg _) zero_le_two)
  rw [mul_pow,Real.sq_sqrt (ht i)]
  exact mul_le_mul_of_nonneg_left (h i) (ht i)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One
end
