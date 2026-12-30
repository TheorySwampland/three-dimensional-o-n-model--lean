module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Nearby.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Prediction
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.FieldSimp

/-! The ratio between the magnetic unit of the reader and the radial
unit used by the wall tests is determined by the joint visit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Joint

open Critical NonGaussian Filter MeasureTheory
open Equator.Rigid (axialUnit normalizedLaw Growth axialUnit_ratio axialUnit_limit)
open Uniqueness.Rank.Radial.Wall.Read (gain)
open Meet.Restart (boxUnit box_factor approach along joint mesh_limit)
open Recovery.Layer.Match (Sphere.sample)
open Recovery.Strong.Mesh (field)
open scoped Topology

local notation "Ω" => SpinConfiguration 2
local notation "M" => Meet.Restart.mesh

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {c : Spacing} {i : ℕ → ℕ}

def readerScale (hν : IsFreeBoundaryState betaChi ν) (L : ℕ) : ℝ :=
  (boxUnit hν (M L)).val / (axialUnit hν (M L)).val

theorem readerScale_eq (hν : IsFreeBoundaryState betaChi ν) (S : LatticeFamily)
    (L : ℕ) (σ : Ω) :
    Recovery.Layer.Match.Sphere.sample ν S L σ =
      readerScale hν L • field S (axialUnit hν) (M L) σ := by
  change (Recovery.Letter.Bump.scale ν L) • S (M L) σ =
    readerScale hν L • (axialUnit hν (M L)).val • S (M L) σ
  rw [readerScale,smul_smul,div_mul_cancel₀ _ (axialUnit hν (M L)).property.ne',box_factor]
  rfl

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (hc : (joint hν S p Q c).NeBot)
    (hi : Tendsto i atTop (approach ν S p Q))

include hS hp hQ hi in
theorem normalized :
    Tendsto (fun n => law ν S (axialUnit hν) (M (i n))) atTop (𝓝 (normalizedLaw Q)) := by
  obtain ⟨_,hg⟩ := Growth.of_twist hν Current.bounded_twist
  have ht : Tendsto i atTop atTop := hi.mono_right inf_le_left
  exact (axialUnit_limit hν hS hp (mesh_limit.comp ht) (along.comp hi) (hg.unit hν hS hp hQ)).1

include hS hp hQ hc hi in
theorem readerScale_limit :
    Tendsto (fun n => readerScale hν (i n)) atTop (𝓝 (c.val / gain Q)) := by
  obtain ⟨_,hg⟩ := Growth.of_twist hν Current.bounded_twist
  have ht : Tendsto i atTop atTop := hi.mono_right inf_le_left
  have h₁ := (Nearby.joint_on_mesh hν hS hp hQ hc).2.comp hi
  have hu := hg.unit hν hS hp hQ
  have h₂ := axialUnit_ratio hν hS hp (mesh_limit.comp ht) (along.comp hi) hu
  refine (h₁.div h₂ (inv_pos.mpr (Real.sqrt_pos.mpr hu)).ne').congr' ?_
  filter_upwards [h₁.eventually_const_lt c.property] with n hn
  change 0 < (boxUnit hν (M (i n))).val * probeNorm ν S p (M (i n)) at hn
  have hpos := pos_of_mul_pos_right hn (boxUnit hν (M (i n))).property.le
  change (boxUnit hν (M (i n))).val * probeNorm ν S p (M (i n)) /
    ((axialUnit hν (M (i n))).val / (probeUnit ν S p (M (i n))).val) = _
  rw [probeUnit,dite_eq_left hpos,readerScale]
  simp only [div_inv_eq_mul]
  exact mul_div_mul_right _ _ hpos.ne'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Joint
end
