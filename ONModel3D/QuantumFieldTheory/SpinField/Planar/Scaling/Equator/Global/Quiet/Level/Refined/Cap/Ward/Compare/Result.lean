module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Compare.Screen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Compare.Ascent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Shift.Sector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Shift.Law

/-! Recovery of the two real disk rows on the open time interval.
One fixed axial column realizes every time, and the second row
vanishes. Generator tests are required only in the same magnetic
sector and only on finite bands. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Compare

open Critical Filter Set
open Equator.Rigid (normalizedKernel)
open Selection.Letter.Packet.Field
open Selection.Letter.Packet.Field.Plane
open Uniqueness.Rank.Radial.Wall.Read (space)
open Stress.Insertion.Radial (Good Eigen Primary state Regular Band raised lowered flow
  transverse_bound band_mono band_lowers band_invariant Lowers lowered_adjoint flow_symm)
open Conserved.Visibility (monochrome)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ a p : ℝ} (s : Radial.System Q Δ) (j : Vertex.Joint Q)
    {x v : space Q Δ} {U : Submodule ℝ (space Q Δ)}
    {w η : ℝ → space Q Δ}
local notation "K₁" => Stress.magneticExtension (normalizedKernel Q)
local notation "E" => space Q Δ
variable {R : Spacing} {b : space Q Δ}
open Stress.Insertion.Radial (flow)

open NonGaussian (betaChi)
variable {ν : Collision.State} {S : LatticeFamily} {p₀ : RealTest} {c : ℝ} {r : Spacing}

include j in
theorem recover (d : Scalar.Law Q c Δ) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p₀ ≠ 0) (hQ : Q ∈ clusterLaws ν S p₀)
    (hr : r.val + 1 ≤ R.val)
    (h : Initial s (Mode.core s c) w η) (ha : Regular a)
    (he : Equations (Mode.core s c) R ha w η) :
    ∃ T : Component Q Δ, T.vector ∈ Mode.core s c ∧ T.Shear ∧
      ∀ t ∈ interval, w t = Port.column T 0 1 r R ∧ η t = 0 := by
  have hm := Conserved.Visibility.core s j d hν hS hp hQ
  have hu : Spin.Rotations (Mode.core s c) := by
    rw [hm]
    exact fun _ hB _ hv => Conserved.Visibility.spatial_mem s hB hv
  obtain ⟨T,hv,hT,hz⟩ := choose s j h hu hr
  have hb := Shift.column_core T 0 d hν hS hp hQ hv hr
  refine ⟨T,hv,hT,agree s (Descendant.core_heat s j d) hm h.inside hb he ?_ hz⟩
  intro i v
  exact sub_eq_zero.mpr (Shift.law T 0 hT hr one_pos ha i v)

include j in
theorem at_origin (d : Scalar.Law Q c Δ) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p₀ ≠ 0) (hQ : Q ∈ clusterLaws ν S p₀)
    (hr : r.val + 1 ≤ R.val)
    (h : Initial s (Mode.core s c) w η) (ha : Regular a)
    (he : Equations (Mode.core s c) R ha w η) :
    ∃ T : Component Q Δ, w 0 = Port.column T 0 1 r R := by
  obtain ⟨T,_,_,ht⟩ := recover s j d hν hS hp hQ hr h ha he
  exact ⟨T,(ht 0 zero_mem).1⟩

include j in
theorem from_tests (d : Scalar.Law Q c Δ) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p₀ ≠ 0) (hQ : Q ∈ clusterLaws ν S p₀)
    (hr : r.val + 1 ≤ R.val)
    (hw : ∀ t ∈ interval, w t ∈ Mode.core s c ∧ η t ∈ Mode.core s c)
    (hs : Column.Symmetric (Mode.core s c) (w 0))
    (h : Criterion s (Mode.core s c) w η) (ha : Regular a)
    (he : Equations (Mode.core s c) R ha w η) :
    ∃ T : Component Q Δ, T.vector ∈ Mode.core s c ∧ T.Shear ∧
      ∀ t ∈ interval, w t = Port.column T 0 1 r R ∧ η t = 0 := by
  have hu : Spin.Rotations (Mode.core s c) := by
    rw [Conserved.Visibility.core s j d hν hS hp hQ]
    exact fun _ hB _ hv => Conserved.Visibility.spatial_mem s hB hv
  exact recover s j d hν hS hp hQ hr (initial s h hu hw hs) ha he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Compare
end
