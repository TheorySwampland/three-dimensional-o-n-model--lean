module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Price.Major
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# A smooth path between the two alternating measurement plans
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.White.Price

open Filter MeasureTheory ProbabilityTheory
open Gaussian (Table law likelihood)
open scoped Topology

variable {I : Type} [Fintype I] {K : Set ℝ} {F G : ℝ → Table I → ℝ} {a b t : ℝ}

/-- Precision moves between the two complementary sets of bands.
The trigonometric parametrization also has derivatives at both endpoints. -/
def amplitude (e : I → Bool) (t : ℝ) (i : I) :=
  Real.sqrt 2 * (if e i then Real.sin t else Real.cos t)

def velocity (e : I → Bool) (t : ℝ) (i : I) :=
  Real.sqrt 2 * (if e i then Real.cos t else -Real.sin t)

def sign (e : I → Bool) (i : I) : ℝ := if e i then 1 else -1

def speed (t : ℝ) := 4 * Real.sin t * Real.cos t

omit [Fintype I] in
theorem amplitude_deriv (e : I → Bool) (i : I) (t : ℝ) :
    HasDerivAt (fun u => amplitude e u i) (velocity e t i) t := by
  unfold amplitude velocity
  by_cases hi : e i
  · simp only [ite_eq_left hi]
    exact (Real.hasDerivAt_sin t).const_mul _
  · simp only [ite_eq_right hi]
    exact (Real.hasDerivAt_cos t).const_mul _

omit [Fintype I] in
theorem continuous_amplitude (e : I → Bool) (i : I) :
    Continuous (fun t => amplitude e t i) :=
  continuous_iff_continuousAt.mpr fun t => (amplitude_deriv e i t).continuousAt

omit [Fintype I] in
theorem continuous_velocity (e : I → Bool) (i : I) :
    Continuous (fun t => velocity e t i) := by
  unfold velocity
  by_cases hi : e i
  · simp only [ite_eq_left hi]
    exact continuous_const.mul Real.continuous_cos
  · simp only [ite_eq_right hi]
    exact continuous_const.mul Real.continuous_sin.neg

omit [Fintype I] in
theorem rate (e : I → Bool) (i : I) (t : ℝ) :
    2 * amplitude e t i * velocity e t i = speed t * sign e i := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  unfold amplitude velocity speed sign
  split <;> nlinarith only [congrArg (fun x => x * Real.sin t * Real.cos t) h]

theorem speed_nonneg (ht : t ∈ Set.Icc 0 (Real.pi/2)) : 0 ≤ speed t :=
  mul_nonneg (mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi ht.1
    (ht.2.trans (by linarith only [Real.pi_pos]))))
      (Real.cos_nonneg_of_neg_pi_div_two_le_of_le
        (by linarith only [ht.1,Real.pi_pos]) ht.2)

omit [Fintype I] in
theorem midpoint (e : I → Bool) (i : I) : amplitude e (Real.pi/4) i = 1 := by
  rw [amplitude,Real.sin_pi_div_four,Real.cos_pi_div_four,ite_self,← mul_div_assoc,
    Real.mul_self_sqrt (by norm_num)]
  norm_num

omit [Fintype I] in
theorem endpoint (e : I → Bool) (i : I) :
    amplitude e (Real.pi/2) i = if e i then Real.sqrt 2 else 0 := by
  simp [amplitude,mul_ite]

omit [Fintype I] in
theorem start (e : I → Bool) (i : I) :
    amplitude e 0 i = if e i then 0 else Real.sqrt 2 := by
  simp [amplitude,mul_ite]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.White.Price
end
