module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Quarter.Real
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Quarter.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Vacuum
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Rigid

/-! At time i the heat of a vector in the unit disk graph is the dilated
conjugate heat of its quarter modular power. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Quarter

open UniqueCFT.Modular
open Complex Filter Set
open scoped Topology InnerProductSpace Real

open Equator.Rigid.Special.Axis.Dilation (Speed Space)
open UniqueCFT.Geometry.Wedge (Motion Translation)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pressure (heat)
open UniqueCFT.Diamond.Domain (vertical)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {G : Ground E} {T : Translation E} {R : ℝ → Motion E}

@[expose] def diskSpace (h : Speed G T) : StandardSubspace E :=
  standard (disk_standard h one_pos).1 (disk_standard h one_pos).2

theorem quarter_heat (h : Speed G T) (S : Space G T R) {x y : E}
    (hx : Graph (diskSpace h) x y) :
    heat S.clock 1 x = scaling h (Real.log 2)
      ((inversion h).push (heat S.clock 1) (Logarithm.power (diskSpace h) x mid)) := by
  obtain ⟨A,hA,hb⟩ := (cones h S).real_boost (fun t => unitary_vacuum _ _ t)
    (fun t => S.fixed _) (disk_standard h one_pos) (middle_disk h S)
  have hu (t : ℝ) (v : E) : S.clock.act t v = clock T t v :=
    DFunLike.congr_fun (S.clock_continues t) v
  have he := transfer (A := A) (B := S.clock) (S := standard h.future.1 h.future.2) hx
    (fun r hr => by rw [hu]; exact hb r hr x)
  have ht := push_heat hA hu zero_le_one (Logarithm.power (diskSpace h) x mid)
  rw [Complex.ofReal_one,one_mul] at ht
  rw [show heat S.clock 1 x = S.clock.act I x by rw [heat,vertical,Complex.ofReal_one,one_mul],he,ht]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Quarter
end
