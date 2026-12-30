module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Embedding
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Corner.Tube
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Corner.Tube

/-! For each aperture strictly above one, the analytic interpolation
and its positive exponential error rate are uniform on the band.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed

open Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Rotation
open Equator.Loop.Time.Lower
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

open Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Length (Band)
open Corner (Tube Triple)
open Surface.Plane.Cone (spatial spatial_forward)

variable (β : Band)

/-- A single strictly positive rate controls all endpoints and all integer shifts. -/
def Full (p η : ℝ) : Prop :=
  ∀ x y : Whole β, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
    ∃ F : Triple → ℂ, Tube p F ∧
      ∀ v : Site, 0 ≤ v 0 → ‖F (v 0,v 2,v 1) - inner ℂ x
        (spatial β (Spectrum.across 0 v) (by simp) ((forward β ^ (v 0).toNat) y))‖ ≤
        Real.exp (-(v 0:ℝ)*η)

theorem full {p : ℝ} (hp : 1 < p) : ∃ η : ℝ, 0 < η ∧ ∀ β : Band, Full β p η := by
  obtain ⟨R,hR,hband⟩ := uniform_vector (sub_pos.mpr hp)
  refine ⟨R^(-(1/4:ℝ)),Real.rpow_pos_of_pos (zero_lt_one.trans_le hR) _,fun β => ?_⟩
  have hr := (Length.input β).reflected
  let L := Spectral.Lattice.layer hr 0
  obtain ⟨I,hI⟩ := embedding β (Sharp.total (XY.freeState β)) L
  obtain ⟨K,_,_,_,_,_,⟨J⟩⟩ := L.exists_joint
  have hj := Trace.joint_axial J hr (by decide : (1:Fin 3) ≠ 0)
  have hk := Trace.joint_axial J hr (by decide : (2:Fin 3) ≠ 0)
  have hd := hband J hr hj hk
  have hcut := J.cut (by decide : (0:Fin 3) ≠ 1) (by decide : (0:Fin 3) ≠ 2)
    (by decide : (1:Fin 3) ≠ 2) hR hj hk
  let D := J.modes hR hj hk
  let π := J.repLow R
  intro x y hx hy
  have hx' : ‖I x‖ ≤ 1 := by rwa [I.norm_map]
  have hy' : ‖I y‖ ≤ 1 := by rwa [I.norm_map]
  refine ⟨_,Corner.tube_of_modes D π hR hd hx' hy',fun v hv => ?_⟩
  have hc := ((spatial_forward β (Spectrum.across 0 v) (by simp)).pow_right (v 0).toNat).eq
  rw [← mul_apply_eq_comp,hc,mul_apply_eq_comp,← hI v hv x y,norm_sub_rev,
    ← inner_sub_right,← sub_apply]
  exact (Sharp.Rapidity.operator_bound _ _ (hcut.error v hv)).trans
    (mul_le_of_le_one_left (Real.exp_pos _).le ((mul_le_of_le_one_left (norm_nonneg _) hx').trans hy'))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed
end
