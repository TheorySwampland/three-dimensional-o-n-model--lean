module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Quadrature.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Smear.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Assembly.Grid

/-! Sum the thermal work over translated stress cells on the chosen diagonal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Diagonal

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Construction
open Response (mesh mesh_val)
open scoped Topology
open QFTInfra.Foundation
open Stress (position)
open Design (fraction fraction_pos fraction_le fraction_bound)

variable {S : LatticeFamily} {Q : FieldLaw 2} {m : ℕ} {d : Design}
    {η c C r D : ℝ} {l : Fin m → Fin 2} {q : Sequence S Q}
open Collision (cell rounded)
open Selection.Network.Eliminate.Origin.Cap.Traction (Steady Room)
open Selection.Observation.Estimate.Discrete.Common.Stokes (Potential pairing velocity)

variable (u : Diagonal q d l r D) {f : Fin m → RealTest} {v : Config 2 m} {P : Potential}

open Stress.Shear.Net

theorem work_limit (hS : IsRawField S) (hF : Motion.Regular (d.limitTensor S Q))
    (hf : Steady f v P) (hr : Room f v P r D) :
    Tendsto (fun k => q.work d (u.i k) (u.pitch k) l hf.compact P r D) atTop
      (𝓝 (∫ x, Motion.mixed (d.limitTensor S Q) l (Selection.Network.Eliminate.Origin.Cap.Traction.current P) f x)) := by
  let F := u.measured hf.compact P
  let G := Motion.mixed (d.limitTensor S Q) l (Selection.Network.Eliminate.Origin.Cap.Traction.current P) f
  let E : Set (Point 2) := Metric.closedBall 0 D
  have hE : IsCompact E := isCompact_closedBall _ _
  have hout {x : Point 2} (hx : x ∉ E) : ¬Active P x := fun h =>
    hx (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact active_bound hr h))
  have hz (k : ℕ) (a : Site) (ha : position (u.spacing k) a ∉ E) : F k a = 0 :=
    u.measured_zero hf.compact (hout ha)
  obtain ⟨C,hb⟩ := u.measured_bound hF hf hr
  have hl (x : Point 2) : Tendsto (fun k => F k (Quadrature.tile (u.spacing k) x)) atTop
      (𝓝 (G x)) := u.measured_limit hS hF hf hr (Quadrature.position_tendsto u.fine x)
  have ht := Quadrature.limit u.fine hE F G (.of_forall hz) hb hl
  have he : (∫ x in E, G x) = ∫ x, G x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => limit_zero (hout hx) f l d S Q
  rw [he] at ht
  refine ht.congr' ?_
  filter_upwards [u.spacing_le] with k hk
  let R := Selection.Network.Eliminate.Origin.Cap.Traction.roots f r D (q.n (u.i k))
  have hv (a : Site) (ha : a ∉ R) : (u.spacing k).val ^ 3 * F k a = 0 := by
    have h₀ : F k a = 0 :=
      u.measured_zero hf.compact (inactive_outside hr (q.lattice (u.i k)) ha)
    rw [h₀,mul_zero]
  rw [tsum_eq_sum hv,← Finset.mul_sum]
  exact congrArg ((u.spacing k).val ^ 3 * ·) (Finset.sum_congr rfl fun a _ =>
    (u.at_cell hS hf.compact P hk a).2.symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Diagonal
end
