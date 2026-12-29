module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Recovery
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Replacement.Prepared
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Coefficient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Spin.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Marked
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Separated
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! The critical magnetic law determines the corrected coefficients on
every compact heating table. Both meshes use one oriented bond source.
All orders, including the empty word, are admitted. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior

open Critical Collision Filter NonGaussian

variable {ν : State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S} {Q : FieldLaw 2}
    {k₀ : ℕ} {C : ℝ}

theorem criticalWords (hν : IsFreeBoundaryState betaChi ν) (hp : p ≠ 0)
    (hb : Bond.AnnularSource ν hS p) (hc : 0 < C) (hf : Dose.Transport.Flow ν k₀ C) :
    Exterior.Input ν S p Q := by
  intro u v hs ht hu hv hl hr
  refine ⟨id,id,strictMono_id,strictMono_id,?_⟩
  exact Exterior.separated hν hs ht (joint hS p hl.1 hr.1)
    (prepared hν hp hb hc hf hs ht hl hr)
    (Spin.spins hν hS hp Current.bounded_twist hs ht hl hr)

theorem fixedOrder (hν : IsFreeBoundaryState betaChi ν) (hp : p ≠ 0)
    (hb : Bond.AnnularSource ν hS p) (hc : 0 < C) (hf : Dose.Transport.Flow ν k₀ C) :
    FixedOrder ν S p Q := by
  have hi : Exterior.Input ν S p Q := criticalWords hν hp hb hc hf
  refine Filter.Eventually.frequently (Eventually.of_forall fun k X hx hy => ?_)
  exact hi.jets hν hS hp (hb.recovers hν) hc hf hx hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior
end
