module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Score.Combine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Score.Weight

/-! The three operations used by the classifier preserve
joint approximation. The threshold cost may depend on the
already chosen smoothing width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Score

open Filter MeasureTheory Critical Uniqueness
open Wall (Pair vacuum rim)
open Wall.Separation (fieldMeasure Decision Annulus Clear)
open Wall.Separation.Patch
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest} {u : ℕ → ℕ}
    {Q : FieldLaw 2} {h : Realizes ν S p u Q} {t : ℝ}
    {ι I : Type*} {l : Filter ι} {j : ι → ℕ} {g : Sheet h l j t I}
    {L B D H J T R : ι → Set Site} {ρ η : ι → Measure (SpinConfiguration 2)}
    {X Y Z : ι → Reading} {ε a b : ℝ}

theorem contract (x y : ℝ) :
    |max 0 (min 1 x) - max 0 (min 1 y)| ≤ |x-y| := by
  rw [max_comm 0,max_comm 0]
  exact (abs_max_sub_max_le_abs ..).trans ((abs_min_sub_min_le_max ..).trans
    (max_le (by simp) le_rfl))

def times : Merge where
  f x y := x*y
  cont := continuous_fst.mul continuous_snd
  bound _ hx _ hy := ⟨mul_nonneg hx.1 hy.1,(mul_le_of_le_one_right hx.1 hy.2).trans hx.2⟩
  cost := 1
  pos := one_pos
  lip x _ y hy z hz w _ := by
    rw [one_mul]
    refine (abs_sub_le _ (z*y) _).trans (add_le_add ?_ ?_)
    · rw [← sub_mul,abs_mul,abs_of_nonneg hy.1]
      exact mul_le_of_le_one_right (abs_nonneg _) hy.2
    rw [← mul_sub,abs_mul,abs_of_nonneg hz.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hz.2

def plus : Merge where
  f x y := max 0 (min 1 (x+y))
  cont := continuous_const.max (continuous_const.min (continuous_fst.add continuous_snd))
  bound _ _ _ _ := ⟨le_max_left ..,max_le zero_le_one (min_le_left ..)⟩
  cost := 1
  pos := one_pos
  lip x _ y _ z _ w _ := by
    rw [one_mul]
    refine (contract (x+y) (z+w)).trans ?_
    rw [add_sub_add_comm]
    exact abs_add_le ..

def threshold (ha : 0 < a) (hb : 0 < b) : Merge where
  f := gate a b
  cont := continuous_const.max (continuous_const.min (continuous_const.add
    (((continuous_const.mul continuous_snd).sub continuous_fst).div_const _)))
  bound _ _ _ _ := gate_bounds ..
  cost := (a+1)/b
  pos := by positivity
  lip x _ y _ z _ w _ := by
    refine (contract _ _).trans ?_
    rw [add_sub_add_left_eq_sub,← sub_div,abs_div,abs_of_pos hb,div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hb.le
    rw [sub_sub_sub_comm,← mul_sub]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_pos ha]
    nlinarith only [abs_nonneg (y-w),mul_nonneg ha.le (abs_nonneg (x-z))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Score
end
