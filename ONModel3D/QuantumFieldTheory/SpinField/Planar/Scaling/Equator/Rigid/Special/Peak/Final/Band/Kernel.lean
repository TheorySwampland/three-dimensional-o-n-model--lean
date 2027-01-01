module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Band.Continuity

/-! Apply the compact-continuity result to each closed
parameter ball. At no stage is a uniform derivative in the
microscopic point argument used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Stress.Fixed Filter MeasureTheory Real Set Metric
open Source.Motion
open QFTInfra.Foundation (Point)
open Optics (Moderate)
open scoped Topology

namespace Band

open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_zero)
open Source.Lattice (Window)
open Source.Insertion (point_bounded point_le drive driveTest)
open Continuity (Bounded Supported)

variable {F : Frame} {w : Window} {A : Type*} [TopologicalSpace A]
    [CompactSpace A] [FirstCountableTopology A]

namespace Chart

variable (p : Chart)

theorem continuous_kernel (hν : IsFreeBoundaryState betaChi F.ν)
    (hρ : 0 < F.ρ) (ha : IsBoundedObservable F.A) (hw : 0 < w.f) :
    Continuous (Function.uncurry (Spatial.body F w p.n p.t p.s p.u)) := by
  rw [continuous_iff_continuousAt]
  intro z
  let S := Metric.closedBall z 1
  have hs : IsCompact S := isCompact_closedBall _ _
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp hs
  refine ContinuousOn.continuousAt (s := S) ?_ (closedBall_mem_nhds _ one_pos)
  rw [continuousOn_iff_continuous_domRestrict]
  let L (a : S) := lengthLog p.t p.s (p.x a.val.1) p.u
  have hl : Continuous (Function.uncurry L) := by
    have hx : Continuous (fun v : S × Point 2 => p.x v.1.val.1) :=
      p.continuous_x.comp (continuous_subtypeVal.fst.comp continuous_fst)
    exact continuous_iff_continuousAt.mpr fun v =>
      Source.Lattice.length_limit tendsto_const_nhds tendsto_const_nhds (hx.tendsto v)
        tendsto_const_nhds (continuous_snd.tendsto v) p.pos
  have hc : Continuous (fun a : S => p.position a.val.1) :=
    p.continuous_position.comp continuous_subtypeVal.fst
  exact (p.continuous_density.comp continuous_subtypeVal.fst).mul
    (reading hν hρ ha (supported hc hw) hl continuous_subtypeVal.snd w.u)

theorem active_body {y z : Point 2}
    (h : Spatial.body F w p.n p.t p.s p.u y z ≠ 0) : p.active y :=
  fun he => h (by
    unfold x at he
    simp only [Spatial.body,Spatial.density,he,zero_mul,zero_div])

theorem in_domain {y : Point 2}
    (h : Approx.nearby (Spatial.body F w p.n p.t p.s p.u) y) : p.domain y := by
  obtain ⟨x,z,hx,hy⟩ := h
  exact p.nearby (p.active_body hx) hy

end Chart

end Band

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
