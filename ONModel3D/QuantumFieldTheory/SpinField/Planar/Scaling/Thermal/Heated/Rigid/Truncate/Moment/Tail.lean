module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Moment.Difference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Moment.Interpolation

/-! Continuous clipping and the moment bound when two or more large translates contribute. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Moment

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress Stress.Fixed Stress.Fixed.Construction Detect
open Detect (gibbsAverage freeCube prediction)
open Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Odd (sparse sparse_apply count count_pos count_one
  count_eq reach cell cell_inside cell_separated)
open Stress.Fixed.Construction.Displacement.Posterior (Local)
open Detect.Displacement.Posterior (normMoment normMoment_nonneg Costs)
open QFTInfra.LatticeMaximalCorrelation (shift shift_shift shift_zero shift_sub)

variable {X : Observable} {t : ℝ} {r : ℕ}

def low (t : ℝ) (X : Observable) : Observable := fun σ => clip t (X σ)
def tail (t : ℝ) (X : Observable) : Observable := X - low t X

theorem low_continuous (t : ℝ) (hX : Continuous X) : Continuous (low t X) :=
  (clip_continuous t).comp hX

theorem low_depends (t : ℝ) (hX : DependsOn X (box r : Set Site)) :
    DependsOn (low t X) (box r : Set Site) := fun _ _ h => congrArg (clip t) (hX h)

theorem tail_continuous (t : ℝ) (hX : Continuous X) : Continuous (tail t X) :=
  hX.sub (low_continuous _ hX)

theorem tail_depends (t : ℝ) (hX : DependsOn X (box r : Set Site)) :
    DependsOn (tail t X) (box r : Set Site) :=
  fun _ _ h => congrArg₂ (· - ·) (hX h) (low_depends t hX h)

theorem tail_abs (ht : 0 ≤ t) (X : Observable) (σ) : |tail t X σ| ≤ |X σ| := by
  rw [tail,Pi.sub_apply,low,clip_error ht]
  exact max_le (sub_le_self _ ht) (abs_nonneg _)

theorem active_tail (ht : 0 ≤ t) {σ} (h : tail t X σ ≠ 0) : t ≤ |X σ| := by
  by_contra! hx
  have ha := abs_pos.mpr h
  rw [tail,Pi.sub_apply,low,clip_error ht,max_eq_right (sub_nonpos.mpr hx.le)] at ha
  exact (lt_irrefl _ ha).elim

theorem tail_moment (β : ℝ) (r p : ℕ) (ht : 0 ≤ t) (hX : Continuous X) :
    normMoment β r p (tail t X) ≤ normMoment β r p X :=
  integral_mono
    ((IsBoundedObservable.of_continuous ((tail_continuous t hX).abs.pow p)).integrable _)
    ((IsBoundedObservable.of_continuous (hX.abs.pow p)).integrable _)
    fun σ => pow_le_pow_left₀ (abs_nonneg _) (tail_abs ht _ σ) p

theorem low_moment (β : ℝ) (r p : ℕ) (ht : 0 ≤ t) (hX : Continuous X) :
    normMoment β r (p+1) (low t X) ≤ t^p * normMoment β r 1 X := by
  have h (x : ℝ) : |clip t x| ≤ |x| := by
    rcases le_total t |x| with hx | hx
    · exact (abs_clip ht _).trans hx
    obtain ⟨hx₁,hx₂⟩ := abs_le.mp hx
    rw [clip,min_eq_right hx₂,max_eq_right hx₁]
  simp only [normMoment,pow_one,← integral_const_mul]
  refine integral_mono
    ((IsBoundedObservable.of_continuous ((low_continuous t hX).abs.pow (p+1))).integrable _)
    (((IsBoundedObservable.of_continuous hX.abs).integrable _).const_mul _) fun σ => ?_
  rw [pow_succ]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (abs_clip ht _) p)
    (h _) (abs_nonneg _) (by positivity)

/-- For one active site the diagonal sum suffices. Otherwise charge a pair of sites. -/
theorem active_power (p : ℕ) (S : Finset Site) (hS : S.Nonempty)
    (x y : Site → ℝ) (ht : 0 < t) (hy : ∀ a, |y a| ≤ |x a|) (hs : ∀ a, y a ≠ 0 → t ≤ |x a|) :
    |∑ a ∈ S, y a|^p ≤ (∑ a ∈ S, |x a|^p) +
      ((S.card:ℝ)^p / t^p) * ∑ a ∈ S, ∑ b ∈ S.erase a, |x a|^p * |x b|^p := by
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image S (fun a => |x a|) hS
  by_cases hz : ∀ j ∈ S, j ≠ i → y j = 0
  · rw [Finset.sum_eq_single i hz (fun h => (h hi).elim)]
    refine (pow_le_pow_left₀ (abs_nonneg _) (hy i) _).trans ?_
    exact (Finset.single_le_sum (f := fun a => |x a| ^ p) (fun _ _ => by positivity) hi).trans
      (le_add_of_nonneg_right (by positivity))
  push Not at hz
  obtain ⟨j, hj, hji, hj'⟩ := hz
  have he : |∑ a ∈ S, y a| ≤ (S.card : ℝ) * |x i| := by
    rw [← nsmul_eq_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_card_nsmul _ _ _ fun a ha => (hy a).trans (hmax a ha))
  have hc : |x i|^p * t^p ≤ ∑ a ∈ S, ∑ b ∈ S.erase a, |x a|^p * |x b|^p := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le (hs j hj') p)
      (by positivity : 0 ≤ |x i| ^ p)).trans ?_
    exact (Finset.single_le_sum (f := fun b => |x i|^p * |x b|^p)
      (fun _ _ => by positivity) (Finset.mem_erase.mpr ⟨hji,hj⟩)).trans
      (Finset.single_le_sum (f := fun a => ∑ b ∈ S.erase a, |x a|^p * |x b|^p)
        (fun _ _ => by positivity) hi)
  refine (pow_le_pow_left₀ (abs_nonneg _) he _).trans
    ((le_of_eq ?_).trans ((mul_le_mul_of_nonneg_left hc (by positivity :
      0 ≤ (S.card : ℝ)^p / t^p)).trans (le_add_of_nonneg_left (by positivity))))
  rw [mul_pow]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Moment
end
