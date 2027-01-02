module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Nest.Pivot
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Nest.Invert
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The reflected array and the normalized original array satisfy the same local scale condition at the next generation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Nest

open QFTInfra.Foundation (Point)
open QFTInfra.CFT (inversion)
open Network.Diagram (radius_triangle radius_distance_comm)
open Stress.Geometry (radius_smul radius_pos)
open Critical (Spacing)
open scoped Classical

local notation "ρ" => QFTInfra.Foundation.radius (d := 2)

variable {x y z u v : Point 2} {r R t : ℝ} {f : Point 2 → Point 2} {k : Point 2 → ℝ}

open Network.Mobius (up radius_up)
variable {a b c : Ring}

namespace Tame

variable (h : Tame a.pos a.size f k)

def reflected (h : Tame a.pos a.size f k) := inversion ∘ h.view

def reciprocal (h : Tame a.pos a.size f k) : Point 2 → ℝ :=
  fun z => h.lens z / ρ (h.view z)

include h

theorem tiny (ht : 1 ≤ t) (hb : b.Below t a) :
    10^10 * (t^2 * b.width k) ≤ a.width k := by
  have hh : b.pos ∈ patch a.pos a.size := hb.subset ht (self_mem b.live.le _)
  have hk := pow_le_pow_left₀ (h.positive _ hh).le (h.compare hh (self_mem a.live.le _)) 2
  have he : 10^10*t^2*(4*b.size) ≤ a.size := by
    rw [Ring.Below,Ring.extent,Ring.hole] at hb
    linarith only [hb,radius_nn (b.pos-a.pos),show 0 ≤ t^2*b.size from
      mul_nonneg (sq_nonneg t) b.live.le]
  calc
    _ ≤ 10^10 * (t^2 * ((2*k a.pos)^2*b.size)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hk b.live.le) (sq_nonneg _)) (by norm_num)
    _ = k a.pos ^ 2 * (10^10*t^2*(4*b.size)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he (sq_nonneg _)

theorem lens_tiny (ht : 1 ≤ t) (hb : b.Below t a) :
    10^8 * (t^2 * b.width h.lens) ≤ 1 := by
  have hw : b.width h.lens = b.width k / h.sphere.val := by
    rw [Ring.width,lens,stretch_sq,mul_assoc,div_eq_inv_mul,Ring.width]
  rw [hw,← mul_div_assoc,← mul_div_assoc,div_le_iff₀ h.sphere.property,one_mul]
  change _ ≤ a.width k / 64
  linarith only [h.tiny ht hb,a.width_pos h.center]

theorem incoming (ht : 1 ≤ t) (hb : b.Below t a) :
    Tame b.pos b.size h.view h.lens :=
  h.visual.smaller (hb.subset ht) b.live (by linarith only [hb.size ht,b.live])

theorem returning (ht : 1 ≤ t) (hb : b.Below t a) :
    Tame b.pos b.size h.reflected h.reciprocal := by
  refine h.visual.invert (hb.subset ht) b.live (hb.size ht).le
    (fun z hz => (h.child_view ht hb hz).1) ?_
  intro z hz
  have hh := h.incoming ht hb
  have hk := pow_le_pow_left₀ (hh.positive _ hz).le (hh.compare hz (self_mem b.live.le _)) 2
  have hl : b.width h.lens ≤ t^2*b.width h.lens :=
    le_mul_of_one_le_left (b.width_nn _) (one_le_pow₀ ht)
  have hm := h.lens_tiny ht hb
  unfold Ring.width at hl hm
  linarith only [hl,hm,mul_le_mul_of_nonneg_right hk b.live.le]

theorem reflected_tiny (ht : 1 ≤ t) (hb : b.Below t a) :
    10^6*(t^2*b.width h.reciprocal) ≤ 1 := by
  have hp := h.incoming ht hb
  have hd := (h.child_view ht hb (self_mem b.live.le _)).1
  have hc : h.reciprocal b.pos ≤ 4*h.lens b.pos := by
    refine (div_le_iff₀ (by linarith only [hd] : 0 < ρ (h.view b.pos))).mpr ?_
    linarith only [mul_le_mul_of_nonneg_left hd hp.center.le]
  have hl := pow_le_pow_left₀ (h.returning ht hb).center.le hc 2
  have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl b.live.le) (sq_nonneg t)
  have he := h.lens_tiny ht hb
  unfold Ring.width at he ⊢
  linarith only [hh,he]

end Tame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Nest
end
