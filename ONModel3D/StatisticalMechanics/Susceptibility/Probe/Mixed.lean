module

public import ONModel3D.StatisticalMechanics.Susceptibility.Probe.Derivative
public import ONModel3D.StatisticalMechanics.Susceptibility.Probe.Cubic
import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Mean

/-! The mixed charge covariance and the two planar quadratic observables
appearing in its source derivatives. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Probe

open LeeYang
open ExternalField.Decay (continuous_coord)
open LayerBridge.Capacity (mean_add mean_sub)
open QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation (tags)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {D : ℝ} (A : Frame N V E D)

def dot (x y : V) (σ : V → Spin N) :=
  (σ x).val A.i * (σ y).val A.i + (σ x).val A.j * (σ y).val A.j

def wedge (x y : V) (σ : V → Spin N) :=
  (σ x).val A.i * (σ y).val A.j - (σ x).val A.j * (σ y).val A.i

omit [Fintype V] in
theorem continuous_dot (x y : V) : Continuous (dot A x y) :=
  ((continuous_coord x A.i).mul (continuous_coord y A.i)).add
    ((continuous_coord x A.j).mul (continuous_coord y A.j))

omit [Fintype V] in
theorem continuous_wedge (x y : V) : Continuous (wedge A x y) :=
  ((continuous_coord x A.i).mul (continuous_coord y A.j)).sub
    ((continuous_coord x A.j).mul (continuous_coord y A.i))

/-- The mixed derivative `B` in probe.md, in the positive real field. -/
def mixed (f : V → ℝ) (x y : V) := 2 * A.T f x y - A.defect f x y

theorem mixed_nonneg (f : V → ℝ) (x y : V) : 0 ≤ mixed A f x y :=
  sub_nonneg.mpr (defect_le_double A f x y)

theorem mixed_le (f : V → ℝ) (x y : V) : mixed A f x y ≤ 2 * A.T f x y :=
  sub_le_self _ (defect_nonneg A f x y)

theorem mixed_eq (f : V → ℝ) (x y : V) :
    mixed A f x y = mean (A.action f) (dot A x y) - A.m f x * A.m f y := by
  unfold dot
  rw [mean_add _ (F := fun σ => (σ x).val A.i * (σ y).val A.i)
    (G := fun σ => (σ x).val A.j * (σ y).val A.j)
    ((continuous_coord x A.i).mul (continuous_coord y A.i))
    ((continuous_coord x A.j).mul (continuous_coord y A.j)) (continuous_action A f)]
  unfold mixed Frame.defect Frame.T
  ring

theorem mixed_comm (f : V → ℝ) (x y : V) : mixed A f x y = mixed A f y x := by
  have h : dot A x y = dot A y x := by funext σ; simp only [dot, mul_comm]
  rw [mixed_eq, mixed_eq, h, mul_comm]

theorem continuous_mixed (b : V → ℝ) (x y : V) :
    Continuous (fun t : ℝ => mixed A (t • b) x y) :=
  ((continuous_T A b x y).const_mul _).sub (continuous_defect A b x y)

theorem leg_value (f : V → ℝ) (x : V) :
    moment (A.action f) A.j [leg A.i A.j x] = -A.m f x := by
  rw [moment]
  simp [tags, signal_leg A.ij, LayerBridge.Capacity.mean_neg, Frame.m]

theorem mate_value (f : V → ℝ) (x : V) :
    moment (A.action f) A.j [mate A.i A.j x] = A.m f x := by
  rw [moment]
  simp [tags, signal_mate A.ij, Frame.m]

theorem leg_mate_value (f : V → ℝ) (x y : V) :
    moment (A.action f) A.j [leg A.i A.j x, mate A.i A.j y] =
      -mean (A.action f) (dot A x y) := by
  rw [moment, ← LayerBridge.Capacity.mean_neg]
  refine congrArg _ (funext fun σ => ?_)
  simp [tags, signal_leg A.ij, signal_mate A.ij, Complex.mul_re, dot]
  ring

theorem mixed_curve (f : V → ℝ) (x y : V) :
    curve (A.action f) A.j (leg A.i A.j x) (mate A.i A.j y) = mixed A f x y := by
  rw [curve, leg_value, mate_value, leg_mate_value, mixed_eq]
  ring

theorem mean_ray_deriv {F : (V → Spin N) → ℝ} (hF : Continuous F) (b : V → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => mean (A.action (s • b)) F)
      (covariance (A.action (t • b)) F (projection b A.i)) t := by
  rw [Stiffness.Slab.covariance_sum (continuous_action A _) hF]
  exact deriv_mean A hF b t

theorem mixed_deriv (b : V → ℝ) (x y : V) (t : ℝ) :
    HasDerivAt (fun s : ℝ => mixed A (s • b) x y)
      (covariance (A.action (t • b)) (dot A x y) (projection b A.i) -
        (covariance (A.action (t • b)) (fun σ => (σ x).val A.i) (projection b A.i) * A.m (t • b) y +
        A.m (t • b) x * covariance (A.action (t • b)) (fun σ => (σ y).val A.i) (projection b A.i))) t := by
  simp only [mixed_eq]
  exact (mean_ray_deriv A (continuous_dot A x y) b t).fun_sub
    ((mean_ray_deriv A (continuous_coord x A.i) b t).fun_mul
      (mean_ray_deriv A (continuous_coord y A.i) b t))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Probe
end
