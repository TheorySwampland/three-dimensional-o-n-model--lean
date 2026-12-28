module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Purify.Isolated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Double

/-! Use half the actual lattice time for purification and the
other half for physical smoothing. No plane spectral truncation or
unbounded preparation is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Purify

open Filter
open ContinuousLinearMap (adjoint)
open scoped Classical InnerProductSpace Topology
open Detection.Positive (Extension ProductState)
open Positive.Cross.Plane (State embed heat)
open Positive.Disk (extension origin project0)
open Positive.Disk.Split (Outside)
open Positive.Square (Map)
open MeasureTheory StatisticalMechanics PhaseDiagram
open Wall (Observable vacuum)
open Positive.Cross (wave)
open Stiffness.Markov (reindex)
open Stress.Fixed (IsBoundedObservable prediction)
open Stress.Fixed.Construction.WallGate (cost_inner)
open Stress.Fixed.Shell (mirror_le_prediction_bounded)
open Selection.Threshold (Fiber)
open Positive.Cross (Space Frame)
open Positive.Cross.Plane (stable)

variable {ι : Type*} {l : Filter ι} {P : Fiber} {C : Frame P l}
    {N p r : ι → ℕ} {a b t U B : ℝ} {J : ℕ}

theorem Isolated.after (h : Isolated) (ht : Current.BoundedTwist) (hw : Smoothing C N)
    (hn : Tendsto N l atTop) (hr : Tendsto r l atTop)
    (hs : 0 < t) (hp : Tendsto (fun i => (p i:ℝ)/N i) l (𝓝 t))
    (hd : ∀ᶠ i in l, 16*r i ≤ p i) :
    Local C r (fun i => p i + p i) := by
  intro W U hu hW ε he
  have he' := half_pos he
  obtain ⟨a,ha,B,hB,T,hT,h₁⟩ := h.column_bound ht hn hr hs hp hd hu hW he'
  obtain ⟨z,hz⟩ := hw.later hn ha hs hp T hB hT _ he'
  refine ⟨z,?_⟩
  filter_upwards [hW,h₁,hz,hd] with i hi hx hy hi'
  have hw' := later hi.1 (show r i ≤ p i by omega) (p i) (column a (N i) (T i))
  exact (dist_triangle _ _ _).trans ((add_le_add (hw'.trans hx.le) hy).trans_eq (add_halves ε))

theorem Isolated.local (h : Isolated) (ht : Current.BoundedTwist) (hw : Smoothing C N)
    (hn : Tendsto N l atTop) (hj : 4 ≤ J) (hb : 0 < b)
    (hr : Tendsto (fun i => (r i:ℝ)/N i) l (𝓝 b)) :
    Local C r (fun i => distance (r i) J) := by
  obtain _ | k := J
  · omega
  have hp : Tendsto (fun i => (distance (r i) k:ℝ)/N i) l (𝓝 (factor k*b)) :=
    (hr.const_mul (factor k)).congr fun i => by rw [cast_distance,mul_div_assoc]
  have hd : ∀ᶠ i in l, 16*r i ≤ distance (r i) k := by
    refine .of_forall fun i => ?_
    have hi := Nat.mul_le_mul_right (2*r i)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ k by omega))
    unfold distance
    omega
  simp only [distance_add,pow_one,two_mul]
  exact h.after ht hw hn (grows hn hb hr) (mul_pos (factor_pos _) hb) hp hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Purify
