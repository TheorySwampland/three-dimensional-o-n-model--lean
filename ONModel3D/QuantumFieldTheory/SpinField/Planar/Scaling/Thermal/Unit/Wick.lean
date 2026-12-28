module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Unit.Bond
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Kernel.Definition
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Kernel.Bound.Result
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.ChargeCovariance
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.UniqueSpin

/-! Orienting the two heat bonds in both ways gives a four-point
comparison. Ginibre controls the lower side and the two complex Wick
bounds control the upper side, including coincident endpoints. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Unit

open MeasureTheory ProbabilityTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Bridge (fourPoint)
open scoped InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem covariance_eq_fourPoint (ht : IsTranslationInvariant ν) (e g : LatticeBond) :
    covariance (bondValue 2 e) (bondValue 2 g) ν.toMeasure =
      (fourPoint ν e.1 g.1 (target g) (target e) +
        fourPoint ν e.1 (target g) g.1 (target e)) / 2 -
      spinTwoPoint ν (target e - e.1) * spinTwoPoint ν (target g - g.1) := by
  let S : Finset Site := {e.1, target e, g.1, target g}
  let a : ↥S := ⟨e.1, by simp [S]⟩
  let b : ↥S := ⟨target e, by simp [S]⟩
  let c : ↥S := ⟨g.1, by simp [S]⟩
  let d : ↥S := ⟨target g, by simp [S]⟩
  have hm (x y : ↥S) : (XY.moment ν (XY.evaluation x / XY.evaluation y)).re =
      spinTwoPoint ν (y.val - x.val) := by
    rw [← XY.Current.integerCharge_dipole, XY.Current.moment_dipole_real, integral_spin_inner_eq ht]
  have hc (x y : ↥S) :
      (fun σ => (XY.character (XY.evaluation x / XY.evaluation y) σ).re) =
        (fun σ : SpinConfiguration 2 => ⟪(σ x.val).val,(σ y.val).val⟫_ℝ) := by
    funext σ
    rw [XY.inner_eq]
    rfl
  have h := XY.charge_covariance_eq ν (XY.evaluation a / XY.evaluation b)
    (XY.evaluation c / XY.evaluation d)
  rw [hc,hc,hm,hm,div_mul_div_comm,
    div_eq_mul_inv (XY.evaluation a / XY.evaluation b), inv_div, div_mul_div_comm,
    ← NonGaussian.Bridge.fourPoint_eq_moment ν a c b d,
    ← NonGaussian.Bridge.fourPoint_eq_moment ν a d b c,
    NonGaussian.Bridge.fourPoint_comm_right ν a.val c.val,
    NonGaussian.Bridge.fourPoint_comm_right ν a.val d.val] at h
  exact h

theorem bond_covariance_nonneg (hν : IsFreeBoundaryState betaChi ν) (e g : LatticeBond) :
    0 ≤ covariance (bondValue 2 e) (bondValue 2 g) ν.toMeasure := by
  rw [covariance_eq_fourPoint (NonGaussian.Threshold.state_of_free hν).stationary,
    sub_nonneg, mul_comm, free_unique hν NonGaussian.Threshold.free_at_chi]
  exact NonGaussian.Bridge.fourPoint_add_lower NonGaussian.Threshold.betaChi_pos.le _ _ _ _

theorem bond_covariance_le (hν : IsFreeBoundaryState betaChi ν) (e g : LatticeBond) :
    covariance (bondValue 2 e) (bondValue 2 g) ν.toMeasure ≤
      (spinTwoPoint ν (target g - e.1) * spinTwoPoint ν (target e - g.1) +
       spinTwoPoint ν (g.1 - e.1) * spinTwoPoint ν (target e - target g)) / 2 := by
  have ht := (NonGaussian.Threshold.state_of_free hν).stationary
  rw [covariance_eq_fourPoint ht]
  have hu (x y : Site) : 0 ≤ NonGaussian.Bridge.deficit ν e.1 x y (target e) := by
    rw [free_unique hν NonGaussian.Threshold.free_at_chi]
    exact NonGaussian.Bridge.deficit_nonneg NonGaussian.Threshold.betaChi_pos.le _ _ _ _
  have ha := hu g.1 (target g)
  have hb := hu (target g) g.1
  rw [NonGaussian.Bridge.deficit] at ha hb
  rw [← neg_sub (target g) g.1, spinTwoPoint_neg ht] at hb
  linarith only [ha,hb]

/-- The transverse separation of either pair of endpoints is exactly
`n`, independent of the displacement parallel to the bonds. -/
theorem p_le_axial (hν : IsFreeBoundaryState betaChi ν) (n : ℕ) :
    p ν n ≤ NonGaussian.Threshold.axial ν n := by
  let e : LatticeBond := (0,0)
  let g : LatticeBond := (Pi.single 1 (n : ℤ),0)
  have hA := NonGaussian.Threshold.axial_nonneg hν n
  have hb (x y : Site) (hx : (x 1).natAbs = n) (hy : (y 1).natAbs = n) :
      spinTwoPoint ν x * spinTwoPoint ν y ≤ NonGaussian.Threshold.axial ν n ^ 2 := by
    have hu := NonGaussian.Threshold.twoPoint_le_axial hν x 1
    have hv := NonGaussian.Threshold.twoPoint_le_axial hν y 1
    rw [hx] at hu
    rw [hy] at hv
    rw [sq]
    exact mul_le_mul hu hv (NonGaussian.Threshold.twoPoint_nonneg hν y) hA
  apply le_of_sq_le_sq _ hA
  rw [p_sq hν]
  refine (bond_covariance_le hν e g).trans ?_
  have h₁ := hb (target g - e.1) (target e - g.1) (by simp [e,g,target]) (by simp [e,g,target])
  have h₂ := hb (g.1 - e.1) (target e - target g) (by simp [e,g]) (by simp [e,g,target])
  linarith only [h₁,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Unit
