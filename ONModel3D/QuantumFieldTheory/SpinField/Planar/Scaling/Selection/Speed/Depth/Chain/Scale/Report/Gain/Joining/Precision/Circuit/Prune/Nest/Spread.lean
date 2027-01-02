module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Nest.Zoom
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! All transported child balls have the thirtyfold clearance needed by the finite lattice estimate. -/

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

namespace Ring

def spread (t : ℝ) (a : Ring) (k : Point 2 → ℝ) := 16*t^2*a.width k

theorem spread_pos (ht : 1 ≤ t) (a : Ring) (hp : 0 < k a.pos) : 0 < a.spread t k :=
  mul_pos (mul_pos (by norm_num) (pow_pos (zero_lt_one.trans_le ht) _)) (a.width_pos hp)

theorem spread_large (ht : 1 ≤ t) (a : Ring) (k : Point 2 → ℝ) :
    16*a.width k ≤ a.spread t k := by
  rw [spread,mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (a.width_nn _) (one_le_pow₀ ht))
    (by norm_num)

theorem Apart.moves (h : a.Apart t b) (ht : 1 ≤ t)
    (ha : 0 < k a.pos) (hb : 0 < k b.pos) (hab : k a.pos ≤ 8*k b.pos) (hba : k b.pos ≤ 8*k a.pos)
    (he : ρ (f a.pos - f b.pos) = k a.pos*k b.pos*ρ (a.pos-b.pos)) :
    30*(a.spread t k + b.spread t k) < ρ (a.pivot f k - b.pivot f k) := by
  have hp (c : Ring) {p q : ℝ} (hp : 0 < p) (hk : k c.pos = p) (hu : p ≤ 8*q) :
      100*c.spread t k ≤ p*q*c.extent t := by
    have hi := c.live
    have hq := le_trans hu (le_refl _)
    rw [spread,width,hk,extent]
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hq hp.le) (mul_nonneg (sq_nonneg t) hi.le)
    have hg := le_trans hp.le hq
    have hh' : 0 ≤ q := by linarith only [hg]
    linarith only [hh,show 0 ≤ p*q*t^2*c.size by positivity]
  have h₁ := radius_triangle (f a.pos) (a.pivot f k) (f b.pos)
  have h₂ := radius_triangle (a.pivot f k) (b.pivot f k) (f b.pos)
  rw [radius_distance_comm (f a.pos) (a.pivot f k),pivot_eq] at h₁
  rw [pivot_eq] at h₂
  have hu := (mul_le_mul_of_nonneg_left h (mul_pos ha hb).le).trans_eq he.symm
  have hv := hp b hb rfl hba
  rw [mul_comm (k b.pos) (k a.pos)] at hv
  linarith only [hu,h₁,h₂,hp a ha rfl hab,hv,spread_large ht a k,spread_large ht b k,
    spread_pos ht a ha,spread_pos ht b hb]

end Ring

theorem Tame.apart (h : Tame x r f k) (ht : 1 ≤ t) (ha : a.pos ∈ patch x r)
    (hb : b.pos ∈ patch x r) (hd : a.Apart t b) :
    30*(a.spread t k + b.spread t k) < ρ (a.pivot f k-b.pivot f k) := by
  have h₁ := h.positive _ ha
  have h₂ := h.positive _ hb
  exact hd.moves ht h₁ h₂ (by linarith only [h.compare ha hb,h₂])
    (by linarith only [h.compare hb ha,h₁]) (h.metric _ ha _ hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Nest
end
