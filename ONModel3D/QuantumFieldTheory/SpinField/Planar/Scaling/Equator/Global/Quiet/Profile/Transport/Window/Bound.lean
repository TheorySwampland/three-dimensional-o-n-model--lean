module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Window.Apply
import Mathlib.Tactic.Ring

/-! Remove the smoothing from both legs. Only the seventh
seminorms of the density and its derivative enter the cost. -/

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

theorem Stream.window (s : Stream i) (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      let z := varianceUnit ν (Threshold.twoPoint_nonneg hν)
      ∀ {h B D : ℝ} {r : ℕ} {U : Raw} {f : RealTest} {d : Fin 2},
        Smearing n h → 16*n ≤ r → 0 ≤ D → Linear.Entries (inner n) U D →
        ∀ hf : HasCompactSupport ⇑f, Near f →
        (∀ y, ‖y‖ ≤ 1/16384 →
          Stress.Fixed.prediction (moving z (mesh n) h y (0,i) d -
            s.read n U * signal z (mesh n) h y d) r ≤ B) →
        Stress.Fixed.prediction (offset (s.read n U) z n i d f hf 0) r ≤
          Probe.mass f * B + C * (loss (axisDerivative i f) h + D * loss f h) := by
  obtain ⟨J,hJ,hj⟩ := s.marked
  obtain ⟨K,hK,hk⟩ := enlarge_prediction
  obtain ⟨A,hA,ha⟩ := unsmooth hν
  refine ⟨max K J * A,by positivity,?_⟩
  filter_upwards [hk,ha] with n hk' ha' z h B D r U f d hs hw hD hu hf hn he
  let X := s.read n U
  let Y := smoothed z n d f hf h - smoothed z n d f hf 0
  let T := axisDerivative i f
  let ht := compact_axisDerivative i hf
  let V := smoothed z n d T ht h - smoothed z n d T ht 0
  have hr := hs.room
  obtain ⟨hx,hx'⟩ := s.local_read hr hw hu
  obtain ⟨hy,hy',hy''⟩ := ha' hs hf hn d
  obtain ⟨hv,hv',hv''⟩ := ha' hs ht (hn.axis i) d
  have ho := (offset_local (z := z) (i := i) (d := d) hs hw hx hx' hf hn (abs_of_pos hs.pos).le).1
  have h₁ := smooth_prediction hs hw hx hx' hf hn he
  have h₂ := (hk' hw hv hv').trans (mul_le_mul_of_nonneg_left hv'' hK.le)
  have h₃ := hj hr hw hD hu hy hy' hy''
  have hsum : offset X z n i d f hf 0 = offset X z n i d f hf h + (V + X*Y) := by
    unfold V T ht Y offset
    rw [mul_sub]
    abel
  rw [hsum]
  refine (prediction_add_le ho (hv.add (hx.mul hy)) r).trans
    (add_le_add h₁ ((prediction_add_le hv (hx.mul hy) r).trans
      ((add_le_add h₂ h₃).trans ?_)))
  rw [mul_add]
  exact add_le_add
    ((mul_le_mul_of_nonneg_right (le_max_left K J)
      (mul_nonneg hA.le (loss_nonneg T h))).trans_eq (by unfold T; ring))
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right K J) hD)
      (mul_nonneg hA.le (loss_nonneg f h))).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
end
