module

public import ONModel3D.StatisticalMechanics.Susceptibility.Probe.Charge
public import ONModel3D.StatisticalMechanics.Susceptibility.Probe.Slope

/-! The same-sign charge curvature and its real axial derivative. In the
fixed plane, `P` and `Q` are the real and imaginary parts of the product
of the two charges. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Third

open LeeYang
open Probe (charge charge_pair charge_pair_mean leg moment curve leg_value deriv_mean)
open ExternalField.Decay (continuous_coord)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {D : ℝ} (A : Frame N V E D)

def P (x y : V) := charge A.i A.j [x,y]

def Q (x y : V) (σ : V → Spin N) :=
  (σ x).val A.i * (σ y).val A.j + (σ x).val A.j * (σ y).val A.i

omit [Fintype V] in
theorem continuous_P (x y : V) : Continuous (P A x y) := by
  rw [P, charge_pair]
  exact ((continuous_coord x A.i).mul (continuous_coord y A.i)).sub
    ((continuous_coord x A.j).mul (continuous_coord y A.j))

omit [Fintype V] in
theorem continuous_Q (x y : V) : Continuous (Q A x y) :=
  ((continuous_coord x A.i).mul (continuous_coord y A.j)).add
    ((continuous_coord x A.j).mul (continuous_coord y A.i))

theorem defect_eq (f : V → ℝ) (x y : V) :
    A.defect f x y = A.m f x * A.m f y - mean (A.action f) (P A x y) := by
  rw [P, charge_pair_mean, sub_sub_cancel]

theorem defect_comm (f : V → ℝ) (x y : V) : A.defect f x y = A.defect f y x := by
  have h : P A x y = P A y x := Probe.charge_perm _ _ (List.Perm.swap _ _ [])
  rw [defect_eq, defect_eq, h, mul_comm]

theorem moment_pair (f : V → ℝ) (x y : V) :
    moment (A.action f) A.j [leg A.i A.j x, leg A.i A.j y] = mean (A.action f) (P A x y) := by
  simpa [P] using Probe.moment_leg A.ij (A.action f) [x,y]

theorem curve_eq (f : V → ℝ) (x y : V) :
    curve (A.action f) A.j (leg A.i A.j x) (leg A.i A.j y) = A.defect f x y := by
  rw [curve, leg_value, leg_value, moment_pair, neg_mul_neg, defect_eq]

/-- Contribution to the derivative of the deficit from an axial insertion at `z`. -/
def axial (f : V → ℝ) (x y z : V) :=
  covariance (A.action f) (fun σ => (σ x).val A.i) (fun σ => (σ z).val A.i) * A.m f y +
    A.m f x * covariance (A.action f) (fun σ => (σ y).val A.i) (fun σ => (σ z).val A.i) -
    covariance (A.action f) (P A x y) (fun σ => (σ z).val A.i)

theorem defect_deriv (b : V → ℝ) (x y : V) (t : ℝ) :
    HasDerivAt (fun s : ℝ => A.defect (s • b) x y)
      (∑ z, b z * axial A (t • b) x y z) t := by
  simp only [defect_eq]
  refine (((deriv_mean A (continuous_coord x A.i) b t).fun_mul
    (deriv_mean A (continuous_coord y A.i) b t)).fun_sub
      (deriv_mean A (continuous_P A x y) b t)).congr_deriv ?_
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun z _ => by unfold axial Frame.m; ring

theorem differentiable (x y : V) :
    Differentiable ℝ (fun s : ℝ => A.defect (fun _ => s) x y) := by
  have he (s : ℝ) : s • (1 : V → ℝ) = fun _ => s := funext fun _ => mul_one _
  exact fun t => by simpa only [he] using (defect_deriv A 1 x y t).differentiableAt

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Third
end
