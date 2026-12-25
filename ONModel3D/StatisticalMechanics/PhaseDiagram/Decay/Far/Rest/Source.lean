module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Rest.Dominate
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Combine.Paid

/-! The defect as a form in the source, for one nonnegative outer window. A combination of
translates of a source has at most the largest defect of the translates, and a translate of
the source is a translate of the outer window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far

open Finset MeasureTheory
open Duration (Window windowed two)
open Ratio (defect defectForm defectForm_apply)
open Combine (windowed_slide)
open Ratio.Trace (slide)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}

/-- The defect of a combination of sources. -/
theorem defect_combination (h : Threshold.BoundaryState β ν) (hij : i ≠ j) {w : Window}
    (hw : 0 ≤ w) {I : Type*} (S : Finset I) (c : I → ℝ) (f : I → Window) {K : ℝ} (hK : 0 ≤ K)
    (hf : ∀ k ∈ S, defect i j ν (f k) w w ≤ K) :
    defect i j ν (∑ k ∈ S, c k • f k) w w ≤ (∑ k ∈ S, |c k|) ^ 2 * K := by
  have hpair (k l : I) (hk : k ∈ S) (hl : l ∈ S) : |defect i j ν w (f k) (f l)| ≤ K := by
    have h1 := Graph.State.deficit_sq_le h hij hw (f k) (f l)
    have h2 : defect i j ν w (f k) (f k) ≤ K := by rw [← defect_swap]; exact hf k hk
    have h3 : defect i j ν w (f l) (f l) ≤ K := by rw [← defect_swap]; exact hf l hl
    have h4 : 0 ≤ defect i j ν w (f l) (f l) := positive h hij w (f l) hw
    exact abs_le_of_sq_le_sq (h1.trans ((mul_le_mul h2 h3 h4 hK).trans_eq (sq K).symm)) hK
  have he : defect i j ν (∑ k ∈ S, c k • f k) w w =
      ∑ k ∈ S, ∑ l ∈ S, c k * c l * defect i j ν w (f k) (f l) := by
    rw [defect_swap, ← defectForm_apply]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      defectForm_apply, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
  rw [he, sq, sum_mul_sum, sum_mul]
  refine (le_abs_self _).trans ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_))
  rw [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l hl => ?_)
  rw [abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (hpair k l hk hl) (by positivity)

/-- A common translation of the source and the outer window. -/
theorem defect_slide (ht : IsTranslationInvariant ν) (y : Site) (p w : Window) :
    defect i j ν (slide y p) (slide y w) (slide y w) = defect i j ν p w w := by
  have h1 := windowed_slide (i := i) (j := j) ht y {p} {w}
  have h2 := windowed_slide (i := i) (j := j) ht y {p, p} {w, w}
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton] at h1 h2
  simp only [defect, two, Multiset.insert_eq_cons, h1, h2]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far
end
