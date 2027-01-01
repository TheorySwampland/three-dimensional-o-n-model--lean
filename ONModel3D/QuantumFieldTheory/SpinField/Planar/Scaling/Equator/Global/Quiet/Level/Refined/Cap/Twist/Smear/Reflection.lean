module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Smear.Cut
public import UniqueCFT.Analysis.Modular.Invariant
import Mathlib.MeasureTheory.Group.Integral

/-! The conjugated kernel in negative time has two equivalent
forms, using either time reversal of the integration variable or the
complementary standard subspace. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Smear

open Filter MeasureTheory Set
open Complex (I)
open Real (exp)
open scoped Topology Real ComplexConjugate

variable {n : ℕ} {z w : ℂ} {s t L : ℝ}
open UniqueCFT.Modular
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : StandardSubspace H} {x y v : H}

theorem reflected (S : StandardSubspace H) (n : ℕ) (z : ℂ) (x : H) :
    whole S n z x = orbit S n (-conj z) x := by
  unfold whole orbit
  refine Eq.trans ?_ (integral_neg_eq_self
    (fun t => weight n (-conj z) t • unitary S t x) volume)
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [weight_conj,reverse]

theorem complementary (S : StandardSubspace H) (n : ℕ) (z : ℂ) (x : H) :
    whole S n z x = orbit S.symplComp n (conj z) x := by
  refine integral_congr_ae (.of_forall fun t => ?_)
  change conj (weight n z t) • motion S (-t) x =
    weight n (conj z) t • motion S.symplComp t x
  rw [weight_conj,motion_complement]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Smear
end
