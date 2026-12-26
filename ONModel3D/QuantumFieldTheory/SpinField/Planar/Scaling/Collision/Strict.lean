module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Higher
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Record
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop

/-! At the endpoint, finite stopping forces arbitrarily late charge
records. Fusion at these records contradicts a vanishing double collision.
Only the implication from a charge power gain to prefix growth is used. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision

open Critical Filter MeasureTheory NonGaussian

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}

theorem Input.strict_of_double (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hd : DoubleCollision μ) : Δ < 3/4 := by
  refine Fusion.strict_of_double_of_records h hg hd (Fusion.twoScale h.free) ?_
  intro he
  subst Δ
  exact Fusion.records_of_growth h.toRegular hg
    (IntegerCharge.Growth.prefixGrowth_of_power h.free)

theorem Input.consequences (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hd : DoubleCollision μ) :
    Δ < 3/4 ∧ LocalSquare ν z Δ ∧ VanishingCollisions μ := by
  have hs := h.strict_of_double hg hd
  exact ⟨hs, h.toRegular.localSquare hg hs, h.vanishing_of_double (h.unit_covariance hg) hd⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision
