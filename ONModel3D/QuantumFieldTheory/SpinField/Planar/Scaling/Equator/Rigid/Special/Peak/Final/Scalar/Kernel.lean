module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Band.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Scalar.Direction
import Mathlib.Tactic.Positivity

/-! Continuity of the true moving point kernel, including
at zero curvature. The statement uses compact parameter spaces
to maintain a common bound for the physical source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Source.Motion Source.Insertion
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Scalar

variable {F : Frame} {w : Window} {u t s : ℝ} {W ω b : Point 2 → ℝ}

variable {A : Type*} [TopologicalSpace A] [CompactSpace A] [FirstCountableTopology A]
    (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ) (hA : IsBoundedObservable F.A)
    (hw : 0 < w.f)

include hν hρ hA hw

theorem continuous_k {t s : A → ℝ} {x : A → Point 2}
    (ht : Continuous t) (hs : Continuous s) (hx : Continuous x) (hp : ∀ a, 0 ≤ s a) :
    Continuous (fun a => Seam.k F w (t a) (s a) (x a)) :=
  (continuous_const.mul ht).rexp.mul (Band.reading hν hρ hA
    (Band.supported (c := fun _ : A => 0) continuous_const hw)
    (continuous_length ht hs hp).1 (ht.rexp.neg.smul hx) w.u)

theorem continuous_fixed (hs : 0 ≤ s) :
    Continuous (fun p : ℝ × Point 2 => Seam.k F w p.1 s p.2) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  let S := Metric.closedBall x 1
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_closedBall ..)
  have h : ContinuousOn (fun p : ℝ × Point 2 => Seam.k F w p.1 s p.2) S :=
    continuousOn_iff_continuous_domRestrict.mpr (continuous_k hν hρ hA hw
      continuous_subtypeVal.fst continuous_const continuous_subtypeVal.snd (fun _ => hs))
  exact h.continuousAt (Metric.closedBall_mem_nhds x one_pos)

theorem continuous_point (t : ℝ) (hs : 0 ≤ s) : Continuous (Seam.k F w t s) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  let S := Metric.closedBall x 1
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_closedBall ..)
  have h : ContinuousOn (Seam.k F w t s) S :=
    continuousOn_iff_continuous_domRestrict.mpr (continuous_k hν hρ hA hw
      continuous_const continuous_const continuous_subtypeVal (fun _ => hs))
  exact h.continuousAt (Metric.closedBall_mem_nhds x one_pos)

theorem continuous_P {t s : A → ℝ}
    (ht : Continuous t) (hs : Continuous s) (hp : ∀ a, 0 ≤ s a) :
    Continuous (fun a => Seam.P F w (t a) (s a)) := by
  have hL := (continuous_length ht hs hp).1
  have hf := Continuity.source hν
    (show Continuous (Single.window w 0) from
      (cut_smooth w.f).continuous.comp (continuous_id.add continuous_const))
    ((cut_compact hw).comp_homeomorph (Homeomorph.addRight 0)) hL
  exact (continuous_const.mul ht).rexp.mul
    (Continuity.tilted hρ hf (Continuity.insert hν hρ hA hf hL w.u 0))

end Scalar

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
