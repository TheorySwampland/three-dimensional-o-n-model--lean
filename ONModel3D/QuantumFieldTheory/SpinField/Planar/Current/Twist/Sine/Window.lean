module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Clock

/-! Cut the duration of a rooted loop into the time spent near its
root and the time outside. The former is charged to the transverse
two-charge correlation in the original box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine

open StatisticalMechanics Susceptibility.Average NonGaussian
open PhaseDiagram.Threshold (Side Cube project)
open Current.Field Trail

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (R : Rotor V E)

def localTime (S : Finset V) (x : V) : ℝ :=
  line R.base x x (duration S id * Trail.partition R) full / R.Z 1

theorem localTime_nonneg (S : Finset V) (x : V) : 0 ≤ localTime R S x :=
  div_nonneg (line_nonneg _ (mul_nonneg (duration_nonneg S id)
    (partition_nonneg R)) x x full) (R.Z_pos _).le

theorem localTime_eq (S : Finset V) (x : V) :
    2 * localTime R S x = ∑ y ∈ S, direct R x y := by
  simp only [localTime,mark_loop,duration,Finset.sum_mul,id_eq,map_sum,
    ContinuousMap.sum_apply,← Finset.sum_div,← Finset.mul_sum,mul_div_assoc]

theorem localTime_add (S : Finset V) (x : V) :
    localTime R S x + localTime R Sᶜ x = rooted R x := by
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [mul_add,localTime_eq,localTime_eq,← direct_sum,Finset.sum_add_sum_compl]

variable {h : ℝ} {L : Side}

def window (L : Side) (s : ℕ) (x : Cube L) : Finset (Cube L) :=
  (box s).image (fun y => x - project L y)

theorem localTime_le (hh : 0 ≤ h) (s : ℕ) (x : Cube L) :
    localTime (rotor L hh) (window L s x) x ≤ ∑ y ∈ box s, periodicSine L h (project L y) := by
  apply le_of_mul_le_mul_left _ zero_lt_two
  have ht (y : Cube L) : direct (rotor L hh) x y ≤ 2 * periodicSine L h (x-y) := by
    rw [pair_split hh]
    exact le_add_of_nonneg_right
      (expectation_nonneg _ (mul_nonneg (time_nonneg _) (time_nonneg _)))
  rw [localTime_eq,Finset.mul_sum]
  refine (Finset.sum_le_sum (fun y _ => ht y)).trans ?_
  unfold window
  refine (Finset.sum_image_le_of_nonneg (f := fun z => 2 * periodicSine L h (x-z))
    (fun _ _ => mul_nonneg zero_le_two (periodic_sine_nonneg hh _))).trans_eq ?_
  simp only [sub_sub_cancel]

/-- Sum of all the times outside the box about the respective root. -/
def outside (L : Side) (hh : 0 ≤ h) (s : ℕ) :=
  ∑ x, localTime (rotor L hh) (window L s x)ᶜ x

theorem periodic_window (hh : 0 ≤ h) (s : ℕ) (L : Side) :
    (Fintype.card (Cube L):ℝ) * (2 * ∑ z, periodicSine L h z) ≤
      (Fintype.card (Cube L):ℝ) * (2 * ∑ y ∈ box s, periodicSine L h (project L y)) +
      2 * outside L hh s + expectation (rotor L hh) (clock (Cube L) ^ 2) := by
  have hu (x : Cube L) : rooted (rotor L hh) x ≤
      (∑ y ∈ box s, periodicSine L h (project L y)) +
      localTime (rotor L hh) (window L s x)ᶜ x := by
    rw [← localTime_add _ (window L s x)]
    exact add_le_add (localTime_le hh s x) le_rfl
  have hs := Finset.sum_le_sum (s := Finset.univ) fun x _ => hu x
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hs
  rw [row_identity hh]
  refine add_le_add ((mul_le_mul_of_nonneg_left hs zero_le_two).trans_eq ?_) le_rfl
  rw [mul_add,mul_left_comm]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine
end
