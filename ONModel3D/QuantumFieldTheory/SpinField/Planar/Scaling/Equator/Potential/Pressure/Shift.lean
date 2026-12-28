module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Reading
import Mathlib.Tactic.Ring

/-! Separate the two signed radial observations made by a moving loop. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

namespace Pressure

variable {v : ℝ → ℝ} {V : ℕ → ℝ → ℝ → ℝ} {t : ℕ → ℝ} {T : ℝ}

def front (A : Shoulder) (V : ℕ → ℝ → ℝ → ℝ) (t : ℕ → ℝ) (z : ℕ × ℕ) :=
  (A.delayAt 0 ⟨le_rfl, zero_le_two⟩).front V z.1 (t z.2)

/-- The primitive difference between the first and third radii,
averaged over the shoulder law. -/
def stretch (A : Shoulder) (v : ℝ → ℝ) (s : ℝ) : ℝ :=
  let B := fun x => ∫ u in (0 : ℝ)..x, v u
  ((A.delayAt 2 ⟨zero_le_two, le_rfl⟩).average B s - B s) / 2

theorem continuous_stretch (A : Shoulder) (hv : ∀ a b, IntervalIntegrable v volume a b) :
    Continuous (stretch A v) := by
  have h := intervalIntegral.continuous_primitive hv 0
  exact (((A.delayAt 2 ⟨zero_le_two, le_rfl⟩).continuous_average h).sub h).div_const _

private theorem test_integrable {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 T) (n : ℕ) :
    IntervalIntegrable (fun s => cutoff T n s * f s) volume 0 T :=
  hf.continuousOn_mul (cutoff_smooth T n).continuous.continuousOn

/-- In the tested loop the signed correction leaves two separate
terms. The isolated shoulder contributes the speed at the original
time, with a coefficient independent of the angular table. -/
theorem split (A : Shoulder) (hv : ∀ a b, IntervalIntegrable v volume a b)
    {z : ℕ × ℕ} (hf : IntervalIntegrable (front A V t z) volume 0 T) (n : ℕ) :
    tested (A.motion V t v z) T n = tested (front A V t z) T n +
      (tested (stretch A v) T n - A.delay.coefficient * tested v T n) := by
  have hi := test_integrable hf n
  have hj := test_integrable ((continuous_stretch A hv).intervalIntegrable 0 T) n
  have hk := (test_integrable (hv 0 T) n).const_mul A.delay.coefficient
  have he (s : ℝ) : cutoff T n s * A.motion V t v z s =
      cutoff T n s * front A V t z s + (cutoff T n s * stretch A v s -
        A.delay.coefficient * (cutoff T n s * v s)) := by
    change _ * (front A V t z s + (stretch A v s - A.delay.coefficient * v s)) = _
    ring
  unfold tested
  simp_rw [he]
  rw [intervalIntegral.integral_add hi (hj.sub hk),
    intervalIntegral.integral_sub hj hk, intervalIntegral.integral_const_mul]

end Pressure

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
