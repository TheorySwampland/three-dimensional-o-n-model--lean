module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Cap.Collision
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Travel.Zero
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Descent.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical.Mirror.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Isolate.Geometry

/-! A zero unit reading forces one factor of the reflected
square to vanish on the same mesh path. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Lift

open Collision Filter
open FirstZero.Orbit (Cycle stage stage_le cluster_le reading unitReading)
open FirstZero.Return (Tail)
open Collision.Vertical (Form Allowed center barrier)
open Cloud (Stage spot power)
open scoped Topology

theorem cap_on {ν : Path} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {U : Tail} (h : Snapshot ν S z μ U) {c : ℝ} (hc : 0 < c) (e : Bool) (i j : ℕ)
    (hz : unitReading μ i = 0 ∨ unitReading μ j = 0) (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in (stage U : Filter Stage), ∀ f : Form, Allowed (ν a.2) z e c K a f →
      |f (power (spot (center e) a) i j)| ≤ ε := by
  have ha : (barrier e c).axis = 0 := by cases e <;> rfl
  have hx : (barrier e c).gap (center e) < 0 := by
    cases e
    · exact sub_neg.mpr hc
    · change 1 - c - Pole.tip 0 < 0
      rw [Pole.tip_apply]
      linarith only [hc]
  have hs := ((Cloud.packet_points [center e]).mono (cluster_le U)).other (cluster_le U)
    (List.forall_mem_singleton.mpr hx)
  have hp (k : ℕ) := ((Cloud.smooth_spot (center e)).mono (cluster_le U)).replicate k
  have hne := Cloud.ne_mirror_of_neg hx
  have ht (k : ℕ) := one_collision_on (hp k) (hp k) (stage_le U) h hne
  have hv := ((ht i).mul (ht j)).mul_const K
  have he : reading μ i (center e) ((barrier e c).mirror (center e)) *
      reading μ j (center e) ((barrier e c).mirror (center e)) * K = 0 := by
    rcases hz with hi | hj
    · rw [h.reading_zero hi hne, zero_mul, zero_mul]
    · rw [h.reading_zero hj hne, mul_zero, zero_mul]
  rw [he,ha] at hv
  rw [ha] at hs
  filter_upwards [hs,hv.eventually_le_const (sq_pos_of_pos hε)] with a hA hB f hf
  apply (sq_le_sq₀ (abs_nonneg _) hε.le).mp
  rw [sq_abs]
  refine (hf _ (Cloud.held_power (hA (spot (center e) a) List.mem_cons_self) i j)).trans ?_
  rw [power, Active.inner_tensor (h.free a.2)]
  exact hB

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Lift
