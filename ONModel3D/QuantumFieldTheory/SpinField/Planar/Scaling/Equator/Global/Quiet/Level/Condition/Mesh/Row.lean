module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit.Moving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Position
import Mathlib.Tactic.FieldSimp

/-! A real spacing may be compared to the reciprocal of any integer
width of fixed positive physical size. The same law is obtained,
and the ratio of the source coefficients has its exact scaling power. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Mesh

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi)
open Stress.Fixed.Gap
open Stress.Fixed.Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {Δ r : ℝ} {a : ℕ → Spacing} {m : ℕ → ℕ}

def dose (z : Collision.UnitFn) (a : Spacing) := a.val^3 * (z a).val

theorem dose_pos (z : Collision.UnitFn) (a : Spacing) : 0 < dose z a :=
  mul_pos (pow_pos a.property _) (z a).property

theorem along (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (ha : Vanishing a) (hl : Tendsto (fun j => law ν S (probeUnit ν S p) (a j)) atTop (𝓝 Q))
    (hs : Scales Q Δ) (c : Spacing) (hm : Tendsto m atTop atTop) (hr : 0 < r)
    (h : Tendsto (fun j => (a j).val * m j) atTop (𝓝 r)) :
    let z := Collision.adjust c (probeUnit ν S p)
    Tendsto (fun j => law ν S (probeUnit ν S p) (mesh (m j))) atTop (𝓝 Q) ∧
    Tendsto (fun j => dose z (a j) / Report.scale z (m j)) atTop (𝓝 (r^(3-Δ))) := by
  intro z
  let t : Spacing := ⟨r⁻¹,inv_pos.mpr hr⟩
  let u (j : ℕ) : Spacing := ⟨(mesh (m j)).val / (a j).val,
    div_pos (mesh _).property (a _).property⟩
  have hu : Tendsto u atTop (𝓝 t) := by
    apply tendsto_subtype_rng.mpr
    refine (h.inv₀ hr.ne').congr' ?_
    filter_upwards [hm.eventually_gt_atTop 0] with j hj
    change ((a j).val * m j)⁻¹ = (mesh (m j)).val / (a j).val
    rw [mesh_val hj,mul_inv,div_eq_mul_inv,mul_comm]
  have he (j) : Dilation.mesh (u j) (a j) = mesh (m j) :=
    Subtype.ext (div_mul_cancel₀ _ (a j).property.ne')
  have hQ : Q ∈ clusterLaws ν S p := ⟨a,ha,hl⟩
  obtain ⟨h₁,h₂⟩ := Orbit.moving_mesh hν hS hp ha hl hu
  simp only [he,Orbit.act_eq_of_scales hν hS hp hQ hs] at h₁
  simp only [he,Orbit.gain_eq_rpow hν hS hp hQ hs] at h₂
  have hg := (h.pow 3).mul h₂
  have ht : r^3 * t.val^Δ = r^(3-Δ) := by
    rw [Real.rpow_sub hr,show t.val = r⁻¹ from rfl,Real.inv_rpow hr.le,div_eq_mul_inv]
    norm_num
  rw [ht] at hg
  refine ⟨h₁,hg.congr' ?_⟩
  filter_upwards [(NonGaussian.Ratio.tendsto_atBot_of_vanishing ha).eventually (probe_pos hν hS hp),
    (NonGaussian.Ratio.tendsto_atBot_of_vanishing (mesh_vanishing.comp hm)).eventually (probe_pos hν hS hp),
    hm.eventually_gt_atTop 0] with j hj hj' hjm
  change 0 < probeNorm ν S p (mesh (m j)) at hj'
  have hc : 0 < c.val := c.property
  have ha' : 0 < (a j).val := (a j).property
  have hm' : (0:ℝ) < m j := Nat.cast_pos.mpr hjm
  simp only [z,dose,Report.scale,Collision.adjust,probeUnit,dite_eq_left hj,dite_eq_left hj',
    mesh_val hjm]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Mesh
end
