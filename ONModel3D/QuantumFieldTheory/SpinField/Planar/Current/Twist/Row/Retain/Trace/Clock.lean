module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Trace.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.Stage

/-! The terminal weight, collision count and clock on a finite set.
All are read on the original vertex space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm

open MeasureTheory NonGaussian Bridge Bridge.Chain
open Long.Cone.Order
open scoped ENNReal

variable {I : Type}

/-- The weights of a finite set of sites. -/
def onSet [DecidableEq I] (A : Finset I) : I → ℝ≥0∞ := fun b => if b ∈ A then 1 else 0

theorem onSet_sum [DecidableEq I] [Fintype I] (A : Finset I) (F : I → ℝ≥0∞) : ∑ b, onSet A b * F b = ∑ b ∈ A, F b := by
  simp only [onSet,ite_mul,one_mul,zero_mul,Finset.sum_ite_mem,Finset.univ_inter]

/-- The whole-path reading of the tuples which are not separated. -/
def crossing (S : Arrival) (q : S.I → ℝ) (Ball : Finset S.I) (o : Site) (ic nc m : ℕ) : Reading S.I := fun s =>
  ((((m+1:ℕ):ℝ≥0∞)+1)^2 + (((m+1:ℕ):ℝ≥0∞)+1)) * (27 * cellMax S o ic nc s) *
    (∑ x ∈ Ball, ENNReal.ofReal (q x - s x))^(m+1)

theorem measurable_crossing (S : Arrival) (q : S.I → ℝ) (Ball : Finset S.I) (o : Site) (ic nc m : ℕ) :
    Measurable (crossing S q Ball o ic nc m) := by
  have h₁ := measurable_cellMax S o ic nc
  have h₂ : Measurable fun s : S.I → ℝ => ∑ x ∈ Ball, ENNReal.ofReal (q x - s x) :=
    Finset.measurable_sum _ fun x _ => (show Measurable fun s : S.I → ℝ => q x - s x by fun_prop).ennreal_ofReal
  exact (measurable_const.mul (h₁.const_mul _)).mul (h₂.pow_const _)

/-- The clock of the ball on the whole path. -/
def ballClock (q : I → ℝ) (Ball : Finset I) : Reading I :=
  fun s => ∑ x ∈ Ball, ENNReal.ofReal (q x - s x)

theorem measurable_ballClock (q : I → ℝ) (Ball : Finset I) : Measurable (ballClock q Ball) :=
  Finset.measurable_sum _ fun x _ => (show Measurable fun s : I → ℝ => q x - s x by fun_prop).ennreal_ofReal


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm
end
