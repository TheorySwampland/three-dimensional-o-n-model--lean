module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Mirror
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Matching a scalar reading by a reflected test

At a fixed positive gap one may scale the trace observable itself.
The required cost is the square of the target divided by the trace
square. This argument allows both signs of the target. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Prediction

open Critical NonGaussian Filter MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : Normal} {q : ℤ}

open ProbabilityTheory

def scale (X : Side ν n q) (a : ℝ) : Side ν n q where
  value := a • X.value
  support := X.support
  finite := X.finite
  above := X.above
  regular := X.regular.smul a

theorem right (X Y : Side ν n q) (a : ℝ) (k : ℕ) :
    X.covariance (scale Y a) k = a * X.covariance Y k := by
  change covariance X.value (a • fun σ => Y.value (σ ∘ n.mirror (q-k))) ν.toMeasure = _
  rw [covariance_smul_right]
  rfl

theorem square (X : Side ν n q) (a : ℝ) (k : ℕ) :
    (scale X a).square k = a^2 * X.square k := by
  rw [Side.square,right]
  change a * covariance (a • X.value) (fun σ => X.value (σ ∘ n.mirror (q-k))) ν.toMeasure = _
  rw [covariance_smul_left, ← mul_assoc, ← sq]
  rfl

def Fits (X : Mirror ν) (j d : ℕ) (B ε a : ℝ) : Prop :=
  ∃ (m k : ℕ) (Y : Side ν X.axis X.level),
    j+1 ≤ m*d ∧ X.trace.square k ≤ B ∧ Y.square (m+k) ≤ B ∧
    |a - X.trace.covariance Y (m+k)| ≤ ε

variable {X : Mirror ν} {j d m k : ℕ} {B ε a : ℝ}

theorem small (hb : 0 ≤ B) (hm : j+1 ≤ m*d) (hx : X.trace.square k ≤ B)
    (ha : |a| ≤ ε) : Fits X j d B ε a := by
  refine ⟨m,k,scale X.trace 0,hm,hx,?_,?_⟩
  · simpa only [square,zero_pow (by norm_num : 2 ≠ 0),zero_mul] using hb
  simpa only [right,zero_mul,sub_zero] using ha

theorem exact_fit (he : 0 ≤ ε) (hm : j+1 ≤ m*d) (hx : X.trace.square k ≤ B)
    (hp : 0 < X.trace.square (m+k)) (ha : a^2 ≤ B * X.trace.square (m+k)) :
    Fits X j d B ε a := by
  refine ⟨m,k,scale X.trace (a / X.trace.square (m+k)),hm,hx,?_,?_⟩
  · rw [square,div_pow,div_mul_eq_mul_div,div_le_iff₀ (sq_pos_of_pos hp),sq (X.trace.square _),← mul_assoc]
    exact mul_le_mul_of_nonneg_right ha hp.le
  rw [right,← Side.square,div_mul_cancel₀ _ hp.ne',sub_self,abs_zero]
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Prediction
end
