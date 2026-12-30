module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Clock
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Stationary

/-! Physical time on the diagonal family. A transfer advances by
two lattice levels at the scale of the corresponding row. The
embedding intertwines the heat semigroup and preserves the vacuum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open Ultra Complex
open Light.Plane (count speed_pos speed_limit)

variable {U : Ultrafilter ℕ} {V : Ultrafilter Index} {t : ℕ → ℝ}
    (b : ℕ → Band) (hv : (V : Filter Index) ≤ mesh U) (ht : Tendsto t U atTop)

def clock (t : ℕ → ℝ) : Flow Wave.Layer :=
  Energy.motion (fun p => transfer (b p.1) p) (fun p => transfer_positive _ p)
    (fun p => transfer_norm _ p) (speed_pos t)

include hv ht in
theorem clock_power {s : ℝ} (hs : 0 < s) :
    (clock b t).evolution V (s*I) = operator V (layerPower b (count t s)) := by
  unfold clock
  refine Energy.motion_power _ _ _ _ (speed_limit hv ht) hs ?_
  exact fun _ => rfl

include ht in
theorem clock_embed {s : ℝ} (hs : 0 < s) (x : Ultra.Space U (family b)) :
    (clock b t).evolution V (s*I) (embed b hv x) =
      embed b hv (operator U (wholePower b (count t s)) x) := by
  rw [clock_power b hv ht hs,power_embed]

theorem step_power_vacuum (β : Band) (m : ℕ) :
    (step β ^ m) (unitVector β) = unitVector β := by
  induction m with
  | zero => rw [pow_zero]; rfl
  | succ m ih =>
    rw [pow_succ',mul_apply_eq_comp,ih,step_vacuum]

theorem wholePower_vacuum (U : Ultrafilter ℕ) (m : ℕ → ℕ) :
    operator U (wholePower b m) (vector U (vacuum b)) = vector U (vacuum b) := by
  rw [operator_vector]
  apply vector_eq U
  refine .of_forall fun i => ?_
  simp only [act_apply,wholePower,vacuum,step_power_vacuum]

include hv ht in
theorem heat_vacuum :
    (clock b t).evolution V I (vector V (state b)) = vector V (state b) := by
  have he := clock_embed b hv ht zero_lt_one (vector U (vacuum b))
  rwa [ofReal_one,one_mul,wholePower_vacuum,embed_vacuum] at he

include hv ht in
theorem clock_vacuum {z : ℂ} (hz : 0 ≤ z.im) :
    (clock b t).evolution V z (vector V (state b)) = vector V (state b) :=
  (clock b t).stationary V (norm_state b V) (heat_vacuum b hv ht) hz

include hv ht in
theorem vacuum_mem : vector V (state b) ∈ (clock b t).regular V := by
  rw [← heat_vacuum b hv ht]
  exact (clock b t).evolution_mem V (by simp) _

def ground (hv : (V : Filter Index) ≤ mesh U) (ht : Tendsto t U atTop) :
    (clock b t).regular V :=
  ⟨vector V (state b),vacuum_mem b hv ht⟩

theorem ground_norm : ‖ground b hv ht‖ = 1 := norm_state b V

theorem ground_fixed {z : ℂ} (hz : 0 ≤ z.im) :
    (clock b t).dynamics V z (ground b hv ht) = ground b hv ht := by
  apply Subtype.ext
  rw [Flow.dynamics_apply _ _ hz]
  exact clock_vacuum b hv ht hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane
end
