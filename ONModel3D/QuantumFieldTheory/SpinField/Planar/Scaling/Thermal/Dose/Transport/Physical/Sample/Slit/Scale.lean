module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Slit.Reads
import Mathlib.Tactic.FieldSimp

/-! The two gauges of the plane identify both slab vectors and
all earlier observations. The input reading scales with the magnetic
action, and a common change of gauge cancels the dilation. -/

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

variable {ι : Type} {l : Filter ι} {U : Ultrafilter ι}
    {P : Fiber} [CompleteSpace P.E] {F : Frame P l} {A : Frame P (U : Filter ι)}
    {G : Motion P} {J : ℕ} {b a t : ℝ} {N m : ι → ℕ}
    {v : ι → State} {x y o : P.E} {T : P.E →L[ℝ] P.E}

theorem reframe {r : ℝ} (hr : 0 < r) (h : Realizes F v (G.L r x)) :
    Realizes (frame F G r) v x := by
  simpa only [Realizes,Cross.Ratio.lift F G hr] using h

theorem cancel {r : ℝ} (G : Motion P) (hr : 0 < r) (ha : 0 < a) (x : P.E) :
    G.L (r*a)⁻¹ (G.L r x) = G.L a⁻¹ x := by
  rw [G.product _ (by positivity) _ hr,show (r*a)⁻¹*r = a⁻¹ by field_simp]

theorem scaled_step {r : ℝ} (G : Motion P) (hr : 0 < r) (ha : 0 < a) (ht : 0 < t) (x : P.E) :
    step G (r*t) (G.L (r*a) x) = G.L r (step G t (G.L a x)) := by
  rw [← G.product _ hr _ ha,Cross.Ratio.covariant G hr ht]

open Thermal.Dose.Transport.Physical.Sample.Tilt (endSite Between joint)
open Stress.Fixed (IsBoundedObservable)
open Wall.Separation.Patch.Density.Retreat (AtSite price)

variable {δ r s : ℝ} {R S : P.E →L[ℝ] P.E} {Y₀ : ι → Observable}

namespace Lift

variable (L : Lift (frame A G a) N a T)
    (K : Lift (frame A G a) N a R)
    (hs : System A G N J b) (hn : Tendsto N (U : Filter ι) atTop)
    (hh : RegularHeat P) (ha : 0 < a)
    (ho : Realizes (frame A G a) (fun _ => origin) o)

variable (L' : Lift (frame A G (r*a)) N (r*a) T)
    (K' : Lift (frame A G (r*a)) N (r*a) R)
    (hr : 0 < r) (ho' : Realizes (frame A G (r*a)) (fun _ => origin) o)

include hs hn hh ha hr ho'

theorem left_scaled (ht : 0 < t) :
    Left (frame A G r) (level N (r*t)) L'.early (step G t (G.L a (T o))) := by
  have h := L'.left hs hn hh (mul_pos hr ha) ho' (mul_pos hr ht)
  rw [scaled_step G hr ha ht] at h
  exact ⟨h.positive,h.early,reframe hr h.limit⟩

theorem right_scaled (ht : 0 < t) (hts : t < s) :
    Right (frame A G r) (level N (r*t)) (L'.late (r*s)) (step G (s-t) (G.L a (T o))) := by
  have h := L'.right hs hn hh (mul_pos hr ha) ho' (mul_pos hr ht)
    (mul_lt_mul_of_pos_left hts hr)
  rw [← mul_sub,scaled_step G hr ha (sub_pos.mpr hts)] at h
  exact ⟨h.positive,h.late,reframe hr h.limit⟩

include ho in
theorem compare {Y₁ : ι → Observable} (h₀ : 0 < s)
    (hx : ∀ᶠ i in U, DependsOn (Y₀ i) (Stiffness.Markov.lower 2 (-1)))
    (hy : ∀ᶠ i in U, DependsOn (Y₁ i) (Stiffness.Markov.lower 2 (-1)))
    (hu : Realizes A (fun i => project0 (Y₀ i)) x)
    (hv : Realizes A (fun i => project0 (Y₁ i)) (G.L r x)) :
    Tendsto (fun i => score (L'.early i) (Y₁ i) (K'.late (r*s) i) -
      score (L.early i) (Y₀ i) (K.late s i)) (U : Filter ι) (𝓝 0) := by
  have h := L'.score_limit K' hs hn hh (mul_pos hr ha) ho' (mul_pos hr h₀) hy hv
  rw [cancel G hr ha,scaled_step G hr ha h₀,cancel G hr ha] at h
  simpa only [sub_self] using h.sub (L.score_limit K hs hn hh ha ho h₀ hx hu)

end Lift
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Slit
end
