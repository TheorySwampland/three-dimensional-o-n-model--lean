module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Slit.Time
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Slit.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Ratio.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Ratio.Full

/-! Vacuum forecasts of a calibrated slit, in the physical disk frame.
Either orientation can advance through an arbitrary positive time gap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Slit

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum predict)
open Cross.Plane (State heat rep value)
open Transfer (plane)
open Rank (Patch element)
open Positive.Opposite (reverse)
open FixedCenter.Large.Projection (lift inner_lift)
open InnerProductSpace (rankOne)
open ContinuousLinearMap (adjoint)
open Stiffness.Markov (upper lower reindex mirror)

variable {h : ℕ} {X Y : Observable}

open Selection.Threshold (Fiber)
open Cone (Realizes Acts Member)
open Positive.Cross (Frame)
open Positive.Cross.Ratio (frame step)
open Delete.Exterior (Motion System)
open Mixing (RegularHeat Advances)

variable {ι : Type*} {l : Filter ι} {U : Ultrafilter ι}
    {P : Fiber} [CompleteSpace P.E] {F : Frame P l} {A : Frame P (U : Filter ι)}
    {G : Motion P} {J : ℕ} {b a t : ℝ} {N m : ι → ℕ}
    {v : ι → State} {x y o : P.E} {T : P.E →L[ℝ] P.E}

omit [CompleteSpace P.E] in
theorem advance (h : Advances F F m x y) (hv : Realizes F v x) :
    Realizes F (fun i => (heat ^ m i) (v i)) y := by
  have ht := Tendsto.add hv h
  rw [zero_add] at ht
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) ht
  rw [← Mixing.transition_embed_pow]
  exact (dist_triangle _ _ _).trans
    (add_le_add (Positive.heat_le Mixing.transition_bound _ _ _) le_rfl)

theorem scaled (ha : 0 < a) (h : Realizes (frame F G a) v x) :
    Realizes F v (G.L a x) := by
  simpa only [Realizes,Cross.Ratio.lift F G ha] using h

theorem unscaled (ha : 0 < a) (h : Realizes F v x) :
    Realizes (frame F G a) v (G.L a⁻¹ x) := by
  simp only [Realizes,Cross.Ratio.lift F G ha,G.product _ ha _ (inv_pos.mpr ha),
    mul_inv_cancel₀ ha.ne',G.identity]
  exact h

namespace Lift

variable (L : Lift (frame A G a) N a T)

def sample (i : ι) := read _ (L.kernel i)

theorem reverse_upper (hx : DependsOn X (Stiffness.Markov.lower 2 0)) :
    DependsOn (reverse X) (Stiffness.Markov.upper 2 0) := by
  intro σ τ h
  apply hx
  intro z hz
  refine h (mirror 2 0 z) ?_
  change 0 ≤ mirror 2 0 z 2
  rw [Stiffness.Markov.mirror_apply]
  change z 2 ≤ 0 at hz
  omega

theorem upper (i : ι) : DependsOn (L.sample i) (Stiffness.Markov.upper 2 0) := by
  have ht := reverse_upper (Opposite.before (L.kernel i))
  rw [reverse_twice] at ht
  exact ht

theorem zero (ho : Realizes (frame A G a) (fun _ => origin) o) :
    Realizes (frame A G a) (fun i => project0 (L.sample i)) (T o) := by
  refine (L.acts.forward _ _ ho).congr' ?_
  filter_upwards [L.good] with i hi
  have h := read_after (L.width i) hi.1 hi.2.1
    (Y := 1) (fun _ _ _ => rfl)
  rw [mul_one] at h
  rw [sample,h]
  rfl

theorem price (i : ι) (hi : (L.kernel i).Bound 1) :
    Stress.Fixed.prediction (L.sample i) (2*size a (N i)) ≤ 1 :=
  Positive.first (L.width i) hi

variable (hs : System A G N J b) (hn : Tendsto N (U : Filter ι) atTop)
    (hh : RegularHeat P) (ha : 0 < a)
    (ho : Realizes (frame A G a) (fun _ => origin) o)
    (ht : 0 < t) (hm : Tendsto (fun i => (m i:ℝ)/N i) (U : Filter ι) (𝓝 t))

include hs hn hh ha ho ht hm

theorem forecast :
    Realizes A (fun i => project0 (atTime (m i) (L.sample i))) (step G t (G.L a (T o))) := by
  simp only [future (L.upper _)]
  exact advance (Cross.Ratio.transfer hs hn hh ht hm _) (scaled ha (L.zero ho))

theorem mirror_forecast :
    Realizes A (fun i => project0 (atTime (-(m i:ℤ)) (reverse (L.sample i))))
      (step G t (G.L a (T o))) := by
  simp only [past (reverse_lower (L.upper _)),project_reverse]
  exact advance (Cross.Ratio.transfer hs hn hh ht hm _) (scaled ha (L.zero ho))

end Lift
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Slit
end
