module

public import ONModel3D.StatisticalMechanics.Cylinder.Gauge.Orbit
public import ONModel3D.StatisticalMechanics.Cylinder.Temporal.Definition
import Mathlib.Tactic

/-! The difference of the two directions in terms of the linear
difference of layer means. The normalization of each layer is kept
exact before taking the limit, including its longitudinal component. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Orientation

open Direction (north layerMean)
open Vacuum (turn orthogonal)
open Mehler (Label)
open Reading (Full Pair)
open scoped InnerProductSpace

variable {N L : ℕ+} {m : ℝ} {S : Finset Label}

def means (p : Layer N L × Layer N L) : Pair N :=
  (layerMean p.1,layerMean p.2)

def increment (m : ℝ) (u v w : SpinSpace N) : SpinSpace N :=
  (m / ‖v‖) • (w - (⟪v + u,w⟫_ℝ / (‖v‖ + ‖u‖)) • (Frame.unit u).val)

private theorem norm_difference (u v : SpinSpace N) (hv : v ≠ 0) (a : ℝ) :
    ⟪v + u,a • (v-u)⟫_ℝ / (‖v‖ + ‖u‖) = a * (‖v‖ - ‖u‖) := by
  have hp := norm_pos_iff.mpr hv
  rw [real_inner_smul_right,inner_add_left,inner_sub_right,inner_sub_right,
    real_inner_comm v u,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
    div_eq_iff (by positivity)]
  ring

theorem increment_apply (hm : 0 < m) (u v : SpinSpace N) (hv : v ≠ 0) (a : ℝ) :
    increment m u v ((a/m) • (v-u)) =
      a • ((Frame.unit v).val - (Frame.unit u).val) := by
  have he : v-u - (‖v‖ - ‖u‖) • (Frame.unit u).val =
      ‖v‖ • ((Frame.unit v).val - (Frame.unit u).val) := by
    rw [smul_sub,sub_smul,Frame.recover,Frame.recover]
    abel
  have hp := norm_pos_iff.mpr hv
  rw [increment,norm_difference u v hv,mul_smul,← smul_sub,he,smul_smul,smul_smul,
    show m / ‖v‖ * (a/m) * ‖v‖ = a by field_simp]

def rotate (g : GroupO N) (p : Pair N) : Pair N :=
  (orthogonal g p.1,orthogonal g p.2)

def orient (m : ℝ) (u : Pair N) (z : Full N S) : Full N S :=
  let g := Gauge.adjust (Frame.unit u.1)
  (orthogonal g (increment m u.1 u.2 z.1),
    fun k => (rotate g (z.2 k).1,rotate g (z.2 k).2))

private theorem mode_turn (A : ℝ) (k : Label) (g : GroupO N) (v : Layer N L) :
    Reading.mode A k (turn L g v) = rotate g (Reading.mode A k v) := by
  simp only [Reading.mode,rotate,Vacuum.turn_apply,map_smul,map_sum]

theorem orient_raw (hm : 0 < m) (A : ℝ) (S : Finset Label)
    (p : Layer N L × Layer N L) (hv : layerMean p.2 ≠ 0) :
    orient m (means p) (Temporal.raw S m A p) =
      Reading.Z S A (Gauge.pairTurn (Gauge.adjust (Frame.normal p.1)) p) := by
  let g := Gauge.adjust (Frame.normal p.1)
  refine Prod.ext ?_ (funext fun k => ?_)
  · change orthogonal g (increment m (layerMean p.1) (layerMean p.2)
      ((Real.sqrt L.val / m) • (layerMean p.2 - layerMean p.1))) =
      Reading.delta (turn L g p.2)
    have he : orthogonal g (Frame.normal p.1).val = (north N).val :=
      congrArg Subtype.val (Gauge.adjust_spec (Frame.normal p.1))
    rw [increment_apply hm _ _ hv,map_smul,map_sub,Reading.delta,Frame.normal_turn g hv,
      Frame.act_val,← he]
    rfl
  · exact Prod.ext (mode_turn A k.val g p.1).symm (mode_turn A k.val g p.2).symm

theorem test_eq (hm : 0 < m) (A : ℝ) (f : Full N S → ℝ)
    (p : Layer N L × Layer N L) (hu : layerMean p.1 ≠ 0) (hv : layerMean p.2 ≠ 0) :
    Gauge.test (fun q => f (Reading.Z S A q)) p =
      f (orient m (means p) (Temporal.raw S m A p)) := by
  rw [Gauge.test,ite_eq_right hu,orient_raw hm A S p hv]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Orientation
end
