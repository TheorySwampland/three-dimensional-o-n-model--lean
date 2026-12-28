module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Rail.Gap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Apply the clearance bounds to each side and estimate the two
areas from the lengths of the enlarged marked sets. The same price
coefficient also suffices for the five short words. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Rail

open UniqueCFT.Geometry.Pulse (Rails)
open UniqueCFT.Geometry.Pulse.Short

variable {L ε η T B m : ℝ} {i : Pair L} {J n : ℕ} {r : ℤ}

theorem move_area (i : Pair L) (d : Drop L) :
    area (d.move i) i = (∫ x, d.top.val x) + (∫ x, d.bottom.val x) := by
  change (∫ x, (i.val.g - (d.move i).val.g) x) +
    (∫ x, ((d.move i).val.k - i.val.k) x) = _
  rw [d.upper_diff, d.lower_diff]

namespace Repeated

variable (a : Repeated i.val T ε η m) (s : Schedule T η B r J)

theorem stage (hn : n ≤ J) :
    Clearance (Drop.run i (a.move s.length) (n + 1)) (Drop.run i (a.move s.length) n)
      (Layer.width r n) (height n) := by
  rw [Drop.run]
  refine ⟨Drop.le _ _, ?_, ?_⟩
  · rw [Drop.upper_diff]
    exact fun _ hx => a.room s hn (fun x => (a.run s.length n x).1)
      (fun x => (a.run s.length n x).2) hx
  · rw [Drop.lower_diff]
    intro x hx
    apply a.swap.room s hn _ _ hx
    · intro y
      change (2 - _) - (2 - _) = _
      rw [sub_sub_sub_cancel_left]
      exact (a.run s.length n y).2
    · intro y
      rw [Rails.swap_k, Rails.swap_k, sub_sub_sub_cancel_left]
      exact (a.run s.length n y).1

theorem size (he : 0 < ε) (n : ℕ) :
    area (Drop.run i (a.move s.length) (n + 1)) (Drop.run i (a.move s.length) n) ≤
      1536 * height n * L * (ε + Layer.span n / T) := by
  rw [Drop.run, move_area]
  refine (add_le_add (a.top.integral s.length n) (a.bottom.integral s.length n)).trans ?_
  have hL := i.val.length
  have hh := height_pos n
  have hp := Layer.span_pos n
  have hT := s.period
  have h₁ : 0 ≤ ε * L * height n := by positivity
  have h₂ : 0 ≤ L * (Layer.span n / T) * height n := by positivity
  rw [show 48 * (L / T) * Layer.span n = 48 * L * (Layer.span n / T) by ring]
  linarith only [h₁, h₂]

end Repeated

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Rail
