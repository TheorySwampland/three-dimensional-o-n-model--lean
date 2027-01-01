module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Continuity.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Insertion.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Kernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! On compact parameter sets the translated tests have
common compact support. The central response is jointly
continuous in the physical center and the probe position. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Stress.Fixed Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Band

open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_zero)
open Source.Lattice (Window)
open Source.Insertion (point_bounded point_le drive driveTest)
open Continuity (Bounded Supported)

variable {F : Frame} {w : Window} {A : Type*} [TopologicalSpace A]
    [CompactSpace A] [FirstCountableTopology A]

omit [CompactSpace A] [FirstCountableTopology A] in
theorem bounded_point (hρ : 0 < F.ρ) {z : A → Point 2} (hz : Continuous z) :
    Bounded (fun a => F.point (z a)) := by
  have hp := Equator.Quiet.Profile.amp_pos F.ν F.t
  exact ⟨fun a => (point_bounded hρ _).1,fun σ => (Frame.point_smooth hρ σ).continuous.comp hz,
    _,(inv_pos.mpr hp).le,fun _ _ => point_le hρ _ _⟩

omit [FirstCountableTopology A] in
theorem supported {c : A → Point 2} (hc : Continuous c) (hw : 0 < w.f) :
    Supported (fun a => Single.window w (c a)) := by
  obtain ⟨D,hd⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨(cut_smooth w.f).continuous.comp (continuous_snd.add (hc.comp continuous_fst)),
    Metric.closedBall 0 (4*w.f+D),isCompact_closedBall ..,fun a y hy => cut_zero hw ?_⟩
  rw [mem_closedBall,dist_zero_right] at hy
  have he := norm_sub_le (y+c a) (c a)
  rw [add_sub_cancel_right] at he
  linarith only [he,hd a (mem_univ _),lt_of_not_ge hy]

theorem reading (hν : IsFreeBoundaryState betaChi F.ν)
    (hρ : 0 < F.ρ) (ha : IsBoundedObservable F.A)
    {W L : A → Point 2 → ℝ} (hW : Supported W) (hl : Continuous (Function.uncurry L))
    {z : A → Point 2} (hz : Continuous z) (u : ℝ) :
    Continuous (fun a => Single.kernel F u (W a) (L a) (z a)) := by
  have hg : Continuous (fun r => Equator.Quiet.Profile.gain F.ν F.t (exp r)) :=
    continuous_iff_continuousAt.mpr fun r => (Source.Insertion.gain_hasDerivAt_exp hν _ r).continuousAt
  have hf : Supported (fun a => F.source (W a) (L a)) :=
    hW.mul (g := fun a y => Equator.Quiet.Profile.gain F.ν F.t (exp (L a y))) (hg.comp hl)
  have hp := bounded_point hρ hz
  have hb := Continuity.plain hρ ha hf u 0
  have hi := Continuity.insert hν hρ ha hf hl u 0
  have he := ((Source.Insertion.continuous_codim hν).comp
    (continuous_const.add (hl.comp (continuous_id.prodMk hz)) : Continuous
      (fun a => F.t + L a (z a)))).neg
  exact (he.mul (hf.joint.comp (continuous_id.prodMk hz))).mul
    ((Continuity.covariance hρ hf hi hp).sub
      (((cut_smooth _).continuous.comp hz).mul (Continuity.tilted hρ hf (hb.mul hp))))

end Band

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
