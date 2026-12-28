module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Magnetic.Mesh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot.Uniform
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Magnetic.Spin

/-! # Independence of magnetic lattice representatives on a dyadic mesh -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling Scaling.Collision Filter MeasureTheory QFTInfra.Foundation
open NonGaussian NonGaussian.Harmonic
open NonGaussian.Harmonic.Magnetic (mesh)
open NonGaussian.Harmonic.Spatial (Lift)
open StatisticalMechanics.PhaseDiagram
open scoped Topology

namespace Magnetic

variable {ν : State} {w : UnitFn} {n : ℕ}

/-- At zero axial distance the Cartesian harmonic reading is the original spin. -/
private theorem coordinate_zero (ν : State) (i : Fin 2) (x : Site) (σ : SpinConfiguration 2) :
    Cartesian.part i (Cartesian.amplitude ν 0 .plus x σ) = (σ x).val i := by
  have hz : Threshold.axial ν 0 = 1 := by
    simpa [Threshold.axial] using (show twoPoint ν 0 = 1 from spinTwoPoint_zero ν)
  change Cartesian.part i ((XY.point (σ x) : ℂ) /
    ((Real.sqrt (Threshold.axial ν 0) : ℝ) : ℂ)) = _
  rw [hz, Real.sqrt_one, Complex.ofReal_one, div_one]
  fin_cases i
  · exact Residence.re_point _
  · exact NonGaussian.Harmonic.Magnetic.im_point _

private theorem spin_read (hν : IsFreeBoundaryState betaChi ν) (w : UnitFn) (k : ℕ)
    (l : Fin n → Fin 2) (x : Fin n → Site) :
    (w (mesh k)).val ^ n * spinMoment ν l x =
      ∑ b : Fin n → Bool, (Cartesian.coeff l b).re *
        Spot.read ν w (Cartesian.direct (fun _ => .plus) b) k x := by
  have he : spinMoment ν l x = Cartesian.lattice ν 0 (fun _ => .plus) l x := by
    simp only [spinMoment, Cartesian.lattice, coordinate_zero]
  rw [he, Cartesian.lattice_eq hν, Finset.mul_sum]
  simp only [Spot.read, Spot.value, Fintype.card_fin]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem simple (b : Fin n → Bool) :
    Spot.Simple (Cartesian.direct (fun _ => .plus) b) := by
  intro i
  cases e : b i <;> simp [Cartesian.direct, Cartesian.side, e, Harmonic.Label.flip]

/-- All real labelings inherit the separated spatial continuity of the charged readings. -/
theorem dyadic_rigid (hw : SeparatedBound ν w) (l : Fin n → Fin 2)
    {v : ℕ → ℕ} (hv : Tendsto v atTop atTop)
    {y : Config 2 n} (hi : Function.Injective y) {x x' : ℕ → Fin n → Site}
    (hx : Lift atTop v x y) (hx' : Lift atTop v x' y) :
    Tendsto (fun k => (w (mesh (v k))).val ^ n * spinMoment ν l (x k) -
      (w (mesh (v k))).val ^ n * spinMoment ν l (x' k)) atTop (𝓝 0) := by
  have ht := tendsto_finsetSum Finset.univ fun b _ =>
    (Spot.Motion.rigid (Spot.motion_on hw (simple b)) hv hi hx hx').const_mul (Cartesian.coeff l b).re
  simpa only [spin_read hw.free, mul_sub, Finset.sum_sub_distrib, mul_zero, Finset.sum_const_zero]
    using ht

end Magnetic

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
