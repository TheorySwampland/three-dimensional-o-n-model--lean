module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Increment

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero

open Critical NonGaussian MeasureTheory QFTInfra.Foundation

/-- For an inversion-invariant ball and a fixed invariant source,
a one-sided comparison of the first zeros at two independent spacings
is equivalent to the full conformal limit with the prescribed dimension. -/
theorem conformal_limit_iff_inversion_test
    (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (p : RealTest) (hp : GaussianProbe p)
    (δ : ℝ) (hd : 0 < δ) (hd' : δ < 3 / 2)
    (h r : ℝ) (hr : 0 < r) (hh : r < h) (hinv : h ^ 2 - r ^ 2 = 1)
    (A : Source) (hA : SupportedIn (axialBall h r) A) (hi : Inverted δ A A) :
    HasConformalLimit ν S δ ↔ InversionTest ν S p (axialBall h r) A δ := by
  have hs : Ball.Shape h r := ⟨hr,hh,hinv⟩
  obtain ⟨T,ht⟩ := Ball.exists_action δ
  exact ⟨Ball.test_of_conformal hν hS hp.ne_zero hd hd' hs ht hA,
    Ball.conformal_of_test hν hS hp hs ht hA hi⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero
