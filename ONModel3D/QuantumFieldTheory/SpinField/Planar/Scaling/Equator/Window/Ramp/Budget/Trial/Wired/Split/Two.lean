module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Exchange.Tag

/-! Two physical paths from the same vertex terminate on the
external field. Record both exit sites before summing the positive
weights. The two sites may coincide. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Split

open NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open Current.Field.Time.Exchange (attach partition tag tag_eq extract_field one_field endAt partition_pos)
open Current.Field.Trail (token full line line_nonneg)
open Thermal.Length.Source (table)

variable {V E : Type} [Fintype V] [Fintype E] (G : NonGaussian.Bridge.Graph V E)
    {f : V → ℝ} (hf : 0 ≤ f) (x : V)

def second :=
  XY.fourier (attach G hf).charge (attach G hf).coupling
    ((XY.evaluation (some x) / XY.evaluation none) ^ 2)

variable [DecidableEq V]

def mass (y z : V) :=
  f y / 2 * (f z / 2) *
    (line G y x (line G z x (partition G hf 1)) full / partition G hf 1 full)

theorem nonneg (y z : V) : 0 ≤ mass G hf x y z := by
  have hp : 0 ≤ partition G hf 1 := fun r => (partition_pos G hf 1 r).le
  exact mul_nonneg (mul_nonneg (div_nonneg (hf y) zero_le_two)
    (div_nonneg (hf z) zero_le_two))
    (div_nonneg (line_nonneg G (line_nonneg G hp z x) y x full)
      (partition_pos G hf 1 full).le)

theorem field_pair :
    endAt G f x (endAt G f x (partition G hf 1)) full =
      partition G hf 1 full * second G hf x := by
  have h := extract_field G hf (u := 1) zero_le_one (token (some x)) (token none)
    (by intro y; simp [token]) x
  rw [one_field G hf zero_le_one,one_smul,one_smul] at h
  have ht : table (full : Current.Field.Trail.Radius V).val 1 = 1 := by
    funext i
    cases i <;> rfl
  rw [← h,tag_eq,ht,Sector.residual_one,second,div_pow]
  simp only [token,XY.Current.monomial_mul,XY.Current.monomial_single,pow_one,sq]

theorem total : second G hf x = ∑ y, ∑ z, mass G hf x y z := by
  apply mul_left_cancel₀ (partition_pos G hf 1 full).ne'
  rw [← field_pair]
  simp only [endAt,Current.Field.Trail.reverse,map_sum,map_smul,
    ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
  unfold mass
  rw [mul_left_comm (partition G hf 1 full),mul_div_cancel₀ _ (partition_pos G hf 1 full).ne',
    mul_assoc,Current.Field.Trail.line_comm G z x y x]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Split
end
