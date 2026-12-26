module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad.Law
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered.Shell
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered.Distance
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered.Fee
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered.Scale

/-! Normalize at outer radius one. The positive cost cancels from
the upper estimate, leaving a bound uniform in the inner radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered

open Scaling Scaling.Collision QFTInfra.Foundation Estimate

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ α : ℝ}
    {H p C B : ℝ} {P T : Pair}

theorem m_bound (h : Quad.Data ν S z μ Δ α) (hb : Book ν z Δ α C)
    (hB : Budget Δ α H C B) (hP : Shape H P) (hT : Shape H T)
    (hp : 0 < p) (hps : Gap H p 1) :
    0 ≤ m ν z α p P T ∧ m ν z α p P T ≤ B := by
  constructor
  · exact mul_nonneg (Real.rpow_nonneg hp.le _) (Quad.nonneg h (apart (hP.scale hp) hT hps))
  · have hu := value_fee h hb hB (hP.scale hp) hT hps
    have he := scale h hP hT hp zero_lt_one hps
    rw [one_smul, div_one] at he
    rw [he, mul_comm B] at hu
    exact (mul_le_mul_iff_right₀ (fee_pos Δ α hp zero_lt_one)).mp hu

theorem m_swap (h : Quad.Data ν S z μ Δ α) (hP : Shape H P) (hT : Shape H T)
    (hp : 0 < p) (hps : Gap H p 1) :
    m ν z α p P T = p^(-α) * value ν z T (p • P) := by
  exact congrArg (p^(-α) * ·) (Quad.swap h (apart (hP.scale hp) hT hps))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered
