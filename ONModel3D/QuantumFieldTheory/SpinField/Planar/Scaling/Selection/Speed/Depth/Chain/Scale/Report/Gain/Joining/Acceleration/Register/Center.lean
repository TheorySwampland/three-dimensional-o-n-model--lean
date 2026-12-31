module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register.Separation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Arm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Control an original fine coordinate in parent units, including
the enlarged protected region of an unmodified diagram. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register

open Finset
open Precision.Count (Connected)
open Stress.Fixed.Construction.Mesh.Root
open Block (width width_pos)
open scoped Classical

variable {X Y Z : Finset Site} {x y z : Site} {H r u δ : ℝ} {m k n : ℕ}
    {D E : Finset (Finset Site)}

open QFTInfra.Foundation (Point)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Critical (Spacing)
open Network Network.Flow
open Network.Flow.Slot (scale scale_lattice scale_le_one)

variable {κ : Type} {F : Frame κ} {a : ℕ}

def fine (m : ℕ) (r : ℝ) (x : Site) : Point 2 := (width m:ℝ)⁻¹ • (r • embed x)

theorem width_real (m : ℕ) : (0:ℝ) < width m := Nat.cast_pos.mpr (width_pos m)

theorem fine_dist (hr : 0 < r) (m : ℕ) (x y : Site) :
    ‖fine m r x - fine m r y‖ = (width m:ℝ)⁻¹ * (r*‖x-y‖) := by
  rw [fine,fine,← smul_sub,← smul_sub,← map_sub,norm_smul_of_nonneg
    (inv_pos.mpr (width_real m)).le,norm_smul_of_nonneg hr.le,embed_norm]

theorem fine_block (m : ℕ) (r : ℝ) (y : Site) :
    fine m r (Block.center 0 m y) = r • embed y := by
  rw [fine,Block.center,zero_add,map_nsmul,← Nat.cast_smul_eq_nsmul ℝ,
    smul_comm r,inv_smul_smul₀ (width_real m).ne']

theorem fine_center (hr : 0 < r) (m : ℕ) (x y : Site) :
    ‖fine m r x - r • embed y‖ = (width m:ℝ)⁻¹ * (r*dist x (Block.center 0 m y)) := by
  rw [← fine_block m r y,fine_dist hr,dist_eq_norm]

theorem Geometry.room (g : Geometry m H r u δ) :
    r*(54*H)+u ≤ r*δ*width m := by
  have he := mul_le_mul_of_nonneg_left g.large g.step.le
  rw [mul_add,mul_div_cancel₀ _ g.step.ne'] at he
  exact he.trans_eq (by ring)

theorem Geometry.reduced (g : Geometry m H r u δ) :
    (width m:ℝ)⁻¹ * u ≤ r*δ := by
  rw [inv_mul_le_iff₀ (width_real _),mul_comm]
  linarith only [g.room,mul_nonneg g.step.le g.positive.le]

theorem Geometry.stays (g : Geometry m H r u δ) (hX : Connected H X) (hx : x ∈ X) :
    ∃ y ∈ title m X, ‖fine m r x - r • embed y‖ + (width m:ℝ)⁻¹ * u ≤ r*(1/2+δ) := by
  obtain ⟨y,hy,he⟩ := covered hX g.positive.le m hx
  refine ⟨y,hy,?_⟩
  rw [fine_center g.step,← mul_add,inv_mul_le_iff₀ (width_real _)]
  have hm : (m:ℝ) ≤ width m/2 := by simp [width]; linarith
  linarith only [mul_le_mul_of_nonneg_left he g.step.le,g.room,mul_le_mul_of_nonneg_left hm g.step.le]

theorem Geometry.replaced (g : Geometry m H r u δ) (ha : (scale F a).val*u ≤ r*δ/10)
    (hx : x ∈ Block.tile 0 m y) :
    ‖fine m r x - r • embed y‖ + (scale F a).val*u ≤ r*(1/2+δ) := by
  have hm : (m:ℝ) ≤ width m/2 := by simp [width]; linarith
  have hh : ‖fine m r x - r • embed y‖ ≤ r/2 := by
    rw [fine_center g.step,inv_mul_le_iff₀ (width_real _)]
    exact (mul_le_mul_of_nonneg_left ((Block.tile_dist hx).trans hm) g.step.le).trans_eq (by ring)
  linarith only [hh,ha,mul_pos g.step g.slack]

theorem Geometry.spare (g : Geometry m H r u δ) (he : H*width m/3 < ‖x-y‖) :
    2*(r*δ) ≤ ‖fine m r x - fine m r y‖ := by
  rw [fine_dist g.step,le_inv_mul_iff₀ (width_real _)]
  have ht : 2*δ ≤ H/3 := by linarith only [g.range,g.thin]
  have hz := mul_le_mul_of_nonneg_left ht (width_real m).le
  linarith only [mul_le_mul_of_nonneg_left hz g.step.le,mul_le_mul_of_nonneg_left he.le g.step.le]

theorem Geometry.original (g : Geometry m H r u δ) (he : H < ‖x-y‖) :
    (width m:ℝ)⁻¹*u + (width m:ℝ)⁻¹*u ≤ ‖fine m r x - fine m r y‖ := by
  rw [fine_dist g.step,← mul_add,← two_mul]
  exact mul_le_mul_of_nonneg_left (g.margin.trans (mul_le_mul_of_nonneg_left he.le g.step.le))
    (inv_pos.mpr (width_real _)).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register
end
