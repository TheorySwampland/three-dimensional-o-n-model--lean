module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Actual.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Actual.Turn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Physical.Vacuum.Empty
import Mathlib.Tactic.Linarith

/-! The constant reading gives the vacuum on either side of the wall.
Centering a tracked observable removes exactly its vacuum coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin

open Filter Finset MeasureTheory Critical Stress NonGaussian
open Equator.Rigid (normalizedLaw normalizedKernel axialUnit)
open Selection.Network.Height
open Selection.Network.Height.Window (readings outer)
open Selection.Network.Eliminate (sampleMesh sampleMesh_val)
open Selection.Letter.Packet.Field Selection.Letter.Packet.Field.Plane.Vertex
open Selection.Letter.Packet.Field.Plane (chamber remote)
open Selection.Letter.Packet.Field.Annulus.Symmetry (fixedEigen action mem_eigen)
open Selection.Letter.Packet.Field.Annulus.Symmetry.Physical
open Uniqueness.Rank.Radial.Wall.Read (space)
open Stress.Insertion.Radial (flow flow_symm)
open Stress.Shear.Positive (vacuum)
open Stress.Shear.Net.Window (empty empty_radial empty_raw empty_valid interior_of_valid raw)
open scoped Topology RealInnerProductSpace

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {Q : FieldLaw 2} {Δ : ℝ} {S : LatticeFamily} {R : Spacing}
    {i : ℕ → ℕ} {hν : IsFreeBoundaryState betaChi ν} (s : Radial.System Q Δ)

local notation "v" => vacuum (normalizedKernel Q) Δ
local notation "G₀" => magneticExtension (normalizedKernel Q)

private def oneReading (V : Set (QFTInfra.Foundation.Point 2)) : readings V :=
  ⟨fun _ => 1,measurable_const,⟨1,fun _ => (abs_one : |(1:ℝ)| = 1).le⟩,by
    intro Ξ _ ρ _ F G _ _ _
    simp⟩

private theorem one_read (R : Spacing) :
    (wallLocal (R := R) le_rfl (oneReading (chamber 0 R))).read s = v := by
  let h := wallLocal (R := R) le_rfl (oneReading (chamber 0 R))
  refine (Radial.inward_single s 0 R (h.vector s) ⟨empty,interior_of_valid empty_valid⟩ ?_).trans
    (empty_radial s.geometry.conformal)
  apply Lp.ext
  filter_upwards [h.represents s,Shear.Net.Law.product_ae s.regular.products
    (empty.place Δ R 0).tests] with ω hw he
  exact hw.trans ((Fintype.prod_empty (ι := Fin 0) _).symm.trans he.symm)

theorem vacuum_fixed (ho : Interaction.OrthogonalLaw (normalizedLaw Q)) : v ∈ fixedEigen s ho 0 := by
  refine ⟨mem_eigen.mpr (Vacuum.empty_fixed s),fun g => ?_⟩
  rw [← one_read s unit,← Annulus.Local.read_transform s ho]
  rfl

private theorem one_outer (hj : Joint Q) : outer s (oneReading (remote 0 unit)) = v := by
  let X := oneReading (remote 0 unit)
  apply ext_inner_left ℝ
  intro z
  have h := Radial.inward_inner s 0 unit ⟨_,chart_inside s 0 unit hj z⟩
    ⟨empty,interior_of_valid empty_valid⟩
  change ⟪chart s hj 0 unit z,raw _ ((empty.invert Δ).place Δ unit 0)⟫ =
    ⟪_,Stress.Shear.Net.Window.radial (normalizedKernel Q) Δ empty⟫ at h
  rw [empty_raw,empty_radial s.geometry.conformal,chart_inward] at h
  have he : Window.ambient Q _ X = Shear.Net.Law.constant (normalizedLaw Q) :=
    Lp.ext ((Window.ambient_ae Q X).trans ((Shear.Net.Law.constant_ae (normalizedLaw Q)).mono fun _ h => h.symm))
  change ⟪z,Radial.outward s 0 unit ⟨_,Window.outer_mem s X⟩⟫ = _
  rw [← chart_outer s 0 unit hj z]
  exact (congrArg (⟪chart s hj 0 unit z,·⟫) he).trans h

variable {s} {X : ℕ → Ω → ℝ} {z : space Q Δ}

theorem tracks_one (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hi : Tendsto i atTop atTop) : Tracks hν S s R i (fun _ _ => 1) v := by
  have h := tracks_inner s hν hS hi (R := R) le_rfl (oneReading (chamber 0 R))
  rw [one_read] at h
  refine h.congr (fun _ => .of_continuous continuous_const) ?_
  filter_upwards [hi.eventually_gt_atTop 0] with n hn
  have hr : R.val ≤ (sampleMesh R (i n)).val*i n := by
    rw [sampleMesh_val R hn,div_mul_cancel₀ _ (Nat.cast_pos.mpr hn).ne']
  rw [Window.inside_val hS _ hr]
  rfl

theorem Tracks.integral (h : Tracks hν S s R i X z) (hS : IsRawField S) (hj : Joint Q)
    (hi : Tendsto i atTop atTop) (hR : R.val < 1/4096)
    (hl : Tendsto (fun n => law ν S (axialUnit hν) (sampleMesh R (i n))) atTop (𝓝 (normalizedLaw Q))) :
    Tendsto (fun n => ∫ σ, X n σ ∂ν.toMeasure) atTop (𝓝 ⟪v,z⟫) := by
  have ht := h.outside hS hj hi hR hl (oneReading (remote 0 unit))
  have hr : Insertion.Radial.UnitRadius R.val := ⟨R.property,by linarith only [hR]⟩
  rw [one_outer s hj,← flow_symm s.geometry.conformal s.geometry.bounded hr,
    Vacuum.empty_fixed s R.val hr,Real.rpow_zero,one_smul] at ht
  refine ht.congr fun n => integral_congr_ae (.of_forall fun σ => ?_)
  exact one_mul _

theorem Tracks.center (h : Tracks hν S s R i X z) (hS : IsRawField S) (hj : Joint Q)
    (hi : Tendsto i atTop atTop) (hR : R.val < 1/4096)
    (hl : Tendsto (fun n => law ν S (axialUnit hν) (sampleMesh R (i n))) atTop (𝓝 (normalizedLaw Q))) :
    Tracks hν S s R i (fun n => Spin.center ν (X n)) (z-⟪v,z⟫ • v) := by
  have hc := (tracks_one (s := s) (R := R) hν hS hi).scale (h.integral hS hj hi hR hl)
  simp only [mul_one] at hc
  exact h.sub hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin
end
