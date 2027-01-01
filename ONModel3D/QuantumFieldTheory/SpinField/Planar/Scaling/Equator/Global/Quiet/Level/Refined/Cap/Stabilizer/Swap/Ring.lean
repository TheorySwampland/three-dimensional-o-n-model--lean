module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Swap.Choice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Circle
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The auxiliary annulus avoids the pole, and inversion exchanges its two open halves. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Swap

open Set Metric Filter
open Corner (circle)
open Cap.Window (ring)
open scoped Topology

variable {c z x y : ℂ} {b i o r s : ℝ} {A B : Set ℂ}

local notation "φ" => circle c b
local notation "T" => ring c i o

theorem distance (c z : ℂ) (b : ℝ) : dist (circle c b z) c = b^2/dist z c := by
  rw [inverse,EuclideanGeometry.dist_inversion_center]

theorem annulus_mem (hi : 0 < i) : z ∈ ring c i o ↔ i < dist z c ∧ dist z c < o := by
  rw [ring,closure_ball _ hi.ne',Set.mem_sdiff,mem_closedBall,mem_ball,not_le,and_comm]

theorem away (hi : 0 < i) : c ∉ closure (ring c i o) := by
  have hb : closure (ring c i o) ⊆ (ball c i)ᶜ :=
    closure_minimal (fun _ hz hy => hz.2 (subset_closure hy)) isOpen_ball.isClosed_compl
  exact fun h => hb h (mem_ball_self hi)

theorem flip_ring (hb : 0 < b) (hi : 0 < i) (ho : 0 < o)
    {i' o' : ℝ} (hi' : 0 < i') (h₁ : i'*o = b^2) (h₂ : o'*i = b^2) :
    circle c b '' ring c i o = ring c i' o' := by
  have hv : Function.Involutive φ := Disk.circle_twice c hb
  rw [hv.image_eq_preimage_symm]
  ext z
  rw [mem_preimage,annulus_mem hi,annulus_mem hi',distance]
  rcases (dist_nonneg (x := z) (y := c)).eq_or_lt with h|h
  · rw [← h,div_zero]
    simp only [not_lt.mpr hi.le,not_lt.mpr hi'.le,false_and]
  rw [lt_div_iff₀ h,div_lt_iff₀ h]
  constructor
  · rintro ⟨hs,ht⟩
    exact ⟨(mul_lt_mul_iff_left₀ ho).mp (by linarith only [ht,h₁]),
      (mul_lt_mul_iff_left₀ hi).mp (by linarith only [hs,h₂])⟩
  rintro ⟨hs,ht⟩
  exact ⟨by linarith only [mul_lt_mul_of_pos_left ht hi,h₂],
    by linarith only [mul_lt_mul_of_pos_left hs ho,h₁]⟩

namespace Narrow

variable (h : Narrow b i o)
include h

theorem fixed (c : ℂ) : circle c b '' ring c i o = ring c i o :=
  flip_ring h.positive h.inside h.outside h.inside h.product
    ((mul_comm ..).trans h.product)

theorem exchange (c : ℂ) : circle c b '' ring c i b = ring c b o :=
  flip_ring h.positive h.inside h.positive h.positive (sq b).symm
    ((mul_comm ..).trans h.product)

theorem avoids : c ∉ ring c i o := fun h' => away h.inside (subset_closure h')

theorem bound (hz : z ∈ T) : 999/1000*b < dist z c ∧ dist z c < 1001/1000*b := by
  obtain ⟨hl,hr⟩ := (annulus_mem h.inside).mp hz
  exact ⟨h.left.trans hl,hr.trans h.right⟩

theorem image_mem (hz : z ∈ T) : φ z ∈ T := by
  have hv := mem_image_of_mem φ hz
  rwa [h.fixed] at hv

theorem tight (hx : x ∈ T) (hy : y ∈ T) :
    dist (φ x) (φ y) ≤ 101/100*dist x y := by
  have hb := h.positive
  have h₁ := (h.bound hx).1
  have h₂ := (h.bound hy).1
  have h₀ : 0 < 999/1000*b := by positivity
  have hd := mul_pos (h₀.trans h₁) (h₀.trans h₂)
  rw [inverse,EuclideanGeometry.dist_inversion_inversion (dist_pos.mp (h₀.trans h₁))
    (dist_pos.mp (h₀.trans h₂))]
  refine mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mpr ?_) dist_nonneg
  linarith only [mul_lt_mul_of_pos_right h₁ h₀,mul_lt_mul_of_pos_left h₂ (h₀.trans h₁),
    sq_nonneg b]

end Narrow

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Swap
end
