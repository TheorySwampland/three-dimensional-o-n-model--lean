module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Row.Insert
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Exchange.Result

/-! A single background dipole changes an unnormalized two-leg reading by at most the product of the two cross readings. Both signs follow from the same labelled exchange. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Row

open MeasureTheory Dipole Bridge.Arm StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.PhaseDiagram.XY (evaluation)
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {u v x y : Site}
  {P : XY.Charge Site} {V : ι → ι → ℝ} {S T : Finset ι} {i j k : ι}
  {U B : ℝ}

def leg (ν : ProbabilityMeasure (SpinConfiguration 2)) (P : XY.Charge Site)
    (x y : Site) := corr ν (P * evaluation x / evaluation y)

theorem leg_nonneg (hν : IsFreeBoundaryState betaChi ν) (P : XY.Charge Site) (x y : Site) :
    0 ≤ leg ν P x y := corr_nonneg hν _

theorem upper (hν : IsFreeBoundaryState betaChi ν) (P : XY.Charge Site) (u v x y : Site) :
    leg ν (P * evaluation u / evaluation v) x y * corr ν P ≤
      leg ν P u v * leg ν P x y + leg ν P u y * leg ν P x v := by
  let Q := P * evaluation u / evaluation v * evaluation x / evaluation y
  have he : Q / P = evaluation x * labels [u] / labels [y,v] := by
    simp only [Q,labels_cons,labels_nil,mul_one]
    apply Additive.ofMul.injective
    simp only [ofMul_div,ofMul_mul]
    abel
  have h := corr_leg hν Q P x [u] [y,v] he
  rw [legSum_cons,legSum_cons,legSum_nil,add_zero,
    show Q * evaluation v / evaluation x = P * evaluation u / evaluation y by
      unfold Q
      apply Additive.ofMul.injective
      simp only [ofMul_div,ofMul_mul]
      abel] at h
  simp only [Q,div_mul_cancel, mul_div_cancel_right] at h
  exact h

theorem lower (hν : IsFreeBoundaryState betaChi ν) (P : XY.Charge Site) (u v x y : Site) :
    leg ν P u v * leg ν P x y ≤
      leg ν (P * evaluation u / evaluation v) x y * corr ν P + leg ν P u y * leg ν P x v := by
  let R := P * evaluation u / evaluation v
  let Q := P * evaluation x / evaluation y
  have he : Q / R = evaluation x * labels [v] / labels [y,u] := by
    simp only [Q,R,labels_cons,labels_nil,mul_one]
    apply Additive.ofMul.injective
    simp only [ofMul_div,ofMul_mul]
    abel
  have h := corr_leg hν Q R x [v] [y,u] he
  rw [legSum_cons,legSum_cons,legSum_nil,add_zero,
    show Q * evaluation u / evaluation x = P * evaluation u / evaluation y by
      unfold Q
      apply Additive.ofMul.injective
      simp only [ofMul_div,ofMul_mul]
      abel,
    show R * evaluation x / evaluation u = P * evaluation x / evaluation v by
      unfold R
      apply Additive.ofMul.injective
      simp only [ofMul_div,ofMul_mul]
      abel] at h
  unfold Q at h
  rw [div_mul_cancel, mul_div_cancel_right, mul_comm (corr ν P),mul_comm _ (corr ν R)] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Row
end
