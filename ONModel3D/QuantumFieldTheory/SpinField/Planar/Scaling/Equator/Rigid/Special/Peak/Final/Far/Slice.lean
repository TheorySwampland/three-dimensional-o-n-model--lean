module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Far.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.Sample

/-! The physical correction and every admissible visit use the same short-distance chain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Scene

open Critical NonGaussian Real Filter Set Stress.Fixed
open Peak Peak.Curvature
open Equator.Quiet.Profile.Insertion (Frame)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
variable (s : Scene hν hS hp)

set_option maxHeartbeats 900000 in
theorem slice (r : Rates) (hb : 0 < r.b) (hw : 16*r.b ≤ s.initial.g.c) :
    ∃ η > (0:ℝ), ∃ N : ℝ, ∀ z, s.Valid z → N ≤ z.depth → z.ν ≤ η →
      Source.Cloud.Slice (s.frame r z.L z.R z.j) s.initial.g.cost (s.size z) z.ν
        (s.initial.g.c*s.depth z.L z.R z.j) (s.window r z.L z.R z.j).v := by
  apply s.deep
  intro z hz ht hv
  apply in_ultra
  intro u hu
  exact Source.Cloud.sampled_slice (E := s.sampleTest) hν s.R.hk s.R.params
    (zero_lt_one.trans s.R.fast).le s.R.reading.table s.R.window s.initial.space
    s.initial.family inter_subset_right hz ht hv hu hb hw r.b₂ r.b₄ r.b_f r.C

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Scene
end
