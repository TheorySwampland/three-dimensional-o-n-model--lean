module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Ward
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Opposite
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Minor
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Power
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.RotorAssociation
import Mathlib.Tactic.Ring

/-! The conditional readings in a hidden plane. All are nonnegative, and the
matrix of equal charges lies below the square of the magnetization,
uniform-phase-diagram/arm/rotation.md, (4), and longitudinal-zero/balance.md, (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane

open MeasureTheory LeeYang PhaseDiagram

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {a b : Fin N}
  {u v : E → I} {J : E → ℝ} {h : I → ℝ}

theorem bracket_character (p : XY.Charge I) (σ : I → Spin N) :
    bracket a b u v J h σ (fun x => XY.re (p x)) =
      XY.fourier (charge u v) (coupling a b u v J h σ) p := by
  rw [XY.fourier_eq, bracket]
  simp only [XY.realTest, ContinuousMap.coe_mk, mul_one]

theorem magnet_nonneg (hJ : ∀ e, 0 ≤ J e) (hh : ∀ i, 0 ≤ h i) (σ : I → Spin N) (i : I) :
    0 ≤ magnet a b u v J h σ i :=
  mul_nonneg (radius_nonneg _) ((XY.fourier_nonneg _ (coupling_nonneg u v hJ hh σ)
    (XY.evaluation i)).trans_eq (bracket_character (XY.evaluation i) σ).symm)

theorem split_nonneg (hJ : ∀ e, 0 ≤ J e) (hh : ∀ i, 0 ≤ h i) (σ : I → Spin N) (i j : I) :
    0 ≤ split a b u v J h σ i j :=
  mul_nonneg (mul_nonneg (radius_nonneg _) (radius_nonneg _))
    ((XY.fourier_nonneg _ (coupling_nonneg u v hJ hh σ)
      (XY.evaluation i * XY.evaluation j)).trans_eq
        (bracket_character (XY.evaluation i * XY.evaluation j) σ).symm)

theorem split_comm (σ : I → Spin N) (i j : I) :
    split a b u v J h σ i j = split a b u v J h σ j i := by
  simp only [split, mul_comm (radius a b (σ i)), mul_comm (_ : Circle)]

theorem pair_comm (σ : I → Spin N) (i j : I) :
    pair a b u v J h σ i j = pair a b u v J h σ j i := by
  rw [pair, pair, mul_comm (radius a b (σ i))]
  exact congrArg _ (congrArg _ (funext fun x => mul_comm _ _))

omit [Fintype I] [Fintype E] in
theorem edgeCoupling_nonneg (hJ : ∀ e, 0 ≤ J e) (σ : I → Spin N) (e : E) :
    0 ≤ edgeCoupling a b u v J σ e :=
  mul_nonneg (hJ e) (mul_nonneg (radius_nonneg _) (radius_nonneg _))

omit [Fintype I] in
theorem siteField_nonneg (hh : ∀ i, 0 ≤ h i) (σ : I → Spin N) (i : I) :
    0 ≤ siteField a b h σ i := mul_nonneg (hh i) (radius_nonneg _)

omit [Fintype I] in
theorem re_points (η : I → Spin 2) (i : I) : XY.re (XY.points I η i) = (η i).val 0 :=
  re_point (η i)

omit [Fintype I] in
theorem im_points (η : I → Spin 2) (i : I) : XY.im (XY.points I η i) = (η i).val 1 :=
  im_point (η i)

theorem pair_nonneg (hJ : ∀ e, 0 ≤ J e) (hh : ∀ i, 0 ≤ h i) (σ : I → Spin N) (i j : I) :
    0 ≤ pair a b u v J h σ i j := by
  refine mul_nonneg (mul_nonneg (radius_nonneg _) (radius_nonneg _)) ?_
  rw [bracket_eq_mean]
  simp only [im_points]
  exact mean_pair_nonneg (edgeCoupling_nonneg hJ σ) (siteField_nonneg hh σ) i j

theorem triple_nonneg (hJ : ∀ e, 0 ≤ J e) (hh : ∀ i, 0 ≤ h i) (σ : I → Spin N) (i k j : I) :
    0 ≤ triple a b u v J h σ i k j := by
  refine mul_nonneg (mul_nonneg (mul_nonneg (radius_nonneg _) (radius_nonneg _))
    (radius_nonneg _)) ?_
  rw [bracket_eq_mean]
  simp only [re_points, im_points, mul_assoc]
  exact mean_triple_nonneg (edgeCoupling_nonneg hJ σ) (siteField_nonneg hh σ) i k j

/-- The first inequality of (4). -/
theorem triple_le (hJ : ∀ e, 0 ≤ J e) (hh : ∀ i, 0 ≤ h i) (σ : I → Spin N) (i k j : I) :
    triple a b u v J h σ i k j ≤ magnet a b u v J h σ i * pair a b u v J h σ k j := by
  have hb : bracket a b u v J h σ (fun x => XY.re (x i) * XY.im (x k) * XY.im (x j)) ≤
      bracket a b u v J h σ (fun x => XY.re (x i)) *
        bracket a b u v J h σ (fun x => XY.im (x k) * XY.im (x j)) := by
    simp only [bracket_eq_mean, re_points, im_points, mul_assoc]
    exact mean_opposite (edgeCoupling_nonneg hJ σ) (siteField_nonneg hh σ) i k j
  refine (mul_le_mul_of_nonneg_left hb (mul_nonneg (mul_nonneg (radius_nonneg _)
    (radius_nonneg _)) (radius_nonneg _))).trans_eq ?_
  rw [magnet, pair]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane
end
