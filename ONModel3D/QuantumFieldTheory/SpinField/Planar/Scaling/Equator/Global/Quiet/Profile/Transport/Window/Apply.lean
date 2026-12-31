module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Window.Marked

/-! From a pointwise marked estimate to a test of the smoothed
cell field. The derivative is moved to the density exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Mesh Response
open Equator.Trace.Source.Local.Report.External
open Selection.Observation.Estimate.Discrete.Common
open OrderedPhase.Wick (axisDerivative)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative tsupport_axisDerivative_subset)
open QFTInfra.LatticeMaximalCorrelation (shift)
open scoped Topology ContDiff

variable {ν : Grid.Law} {z : Spacing → Spacing} {n r : ℕ}
    {f : RealTest} {h D : ℝ} {X : Observable} {i : Fin 3} {d : Fin 2}
open Rigid.Special.WallFilter
open Selection.Observation.Estimate.Discrete (Raw)
variable {U : Raw} {B C K : ℝ}

def offset (X : Observable) (z : Spacing → Spacing) (n : ℕ) (i : Fin 3) (d : Fin 2)
    (f : RealTest) (hf : HasCompactSupport ⇑f) (h : ℝ) : Observable :=
  -smoothed z n d (axisDerivative i f) (compact_axisDerivative i hf) h -
    X * smoothed z n d f hf h

theorem offset_local (hs : Smearing n h) (hw : 16*n ≤ r)
    (hx : IsBoundedObservable X) (ht : DependsOn X (box r : Set Site))
    (hf : HasCompactSupport ⇑f) (hn : Near f) {g : ℝ} (hg : |g| ≤ h) :
    IsBoundedObservable (offset X z n i d f hf g) ∧
      DependsOn (offset X z n i d f hf g) (box r : Set Site) := by
  have hr : inner n ≤ r := by have := hs.room.reach hw; omega
  obtain ⟨ha,ha'⟩ := hs.localize (compact_axisDerivative i hf) (hn.axis i) hg z d
  obtain ⟨hb,hb'⟩ := hs.localize hf hn hg z d
  refine ⟨?_,fun _ _ e => congrArg₂ (· - ·) (congrArg Neg.neg (dependsOn_box_mono hr ha' e))
    (congrArg₂ (· * ·) (ht e) (dependsOn_box_mono hr hb' e))⟩
  rw [offset,← neg_one_smul ℝ]
  exact (ha.smul _).sub (hx.mul hb)

theorem smooth_prediction (hs : Smearing n h) (hw : 16*n ≤ r)
    (hx : IsBoundedObservable X) (ht : DependsOn X (box r : Set Site))
    (hf : HasCompactSupport ⇑f) (hn : Near f)
    (he : ∀ y, ‖y‖ ≤ 1/16384 →
      prediction (moving z (mesh n) h y (0,i) d - X * signal z (mesh n) h y d) r ≤ B) :
    prediction (offset X z n i d f hf h) r ≤ Probe.mass f * B := by
  have hr : 0 < r := by have := hs.room.index_pos; omega
  let V := fun y => moving z (mesh n) h y (0,i) d
  let Y := fun y => signal z (mesh n) h y d
  have hv : Continuous V.uncurry :=
    (Probe.continuous_speed z (mesh n) h i).comp
      (continuous_fst.prodMk ((color d).continuous.comp continuous_snd))
  have hy : Continuous Y.uncurry :=
    (Probe.continuous_signal z (mesh n) h).comp
      (continuous_fst.prodMk ((color d).continuous.comp continuous_snd))
  have hE : offset X z n i d f hf h = average V f - X * average Y f := by
    unfold V Y
    rw [average_moving hs.pos hf,average_signal hs.pos hf]
    rfl
  have hd := (offset_local (z := z) (i := i) (d := d) hs hw hx ht hf hn (abs_of_pos hs.pos).le).2
  rw [hE] at hd ⊢
  exact averaged_prediction hv hy hf hr hx hd fun y hy' => he y (hn y hy')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
end
