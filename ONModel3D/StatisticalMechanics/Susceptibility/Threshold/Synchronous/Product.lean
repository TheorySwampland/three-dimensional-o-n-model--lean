module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Synchronous.Reading

/-! Products and covariances of real characters on the XY lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Synchronous

open MeasureTheory PhaseDiagram

theorem cosine_mul (p q : XY.Charge Site) :
    cosine p * cosine q = (1/2 : ℝ) • (cosine (p*q) + cosine (p/q)) := by
  ext σ
  let x := XY.points Site σ
  change XY.re (p x) * XY.re (q x) =
    (1/2 : ℝ) * (XY.re (p x * q x) + XY.re (p x / q x))
  rw [XY.real_mul,XY.real_div]
  ring

theorem E_cosine_mul (ν : ProbabilityMeasure (SpinConfiguration 2)) (p q : XY.Charge Site) :
    E ν (cosine p * cosine q) = (E ν (cosine (p*q)) + E ν (cosine (p/q)))/2 := by
  rw [cosine_mul,map_smul,map_add,smul_eq_mul,one_div,inv_mul_eq_div]

theorem cov_cosine (ν : ProbabilityMeasure (SpinConfiguration 2)) (p q : XY.Charge Site) :
    cov ν (cosine p) (cosine q) =
      (E ν (cosine (p*q)) + E ν (cosine (p/q)))/2 - E ν (cosine p) * E ν (cosine q) := by
  rw [cov,E_cosine_mul]

theorem IsTest.mul {X Y : Reading} (hX : IsTest X) (hY : IsTest Y) : IsTest (X * Y) := by
  induction hX with
  | zero => rw [zero_mul]; exact .zero
  | add _ _ ih ij => rw [add_mul]; exact .add ih ij
  | smul hc _ ih => rw [smul_mul_assoc]; exact .smul hc ih
  | cosine p =>
    induction hY with
    | zero => rw [mul_zero]; exact .zero
    | add _ _ ih ij => rw [mul_add]; exact .add ih ij
    | smul hc _ ih => rw [mul_smul_comm]; exact .smul hc ih
    | cosine q =>
      rw [cosine_mul]
      exact .smul (by norm_num) (.add (.cosine _) (.cosine _))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Synchronous
end
