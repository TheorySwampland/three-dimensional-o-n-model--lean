module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Shoulder.Finite

/-! At the far end of a meridian a sweep up to a quadrant
has the same two profiles as the endpoint caps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Shoulder

open Real Set Metric
open Bow.Fan (convexChart concaveChart)
open Bow.Contact (Panel)

variable {θ d u w l β : ℝ}

theorem far_outer (h : Panel θ d u β w l) (hu : u ≤ π/2) (b : ℝ) :
    Four θ w l (convexChart θ d b u)
      (fun r => upper (θ,r) d b (b+u)) (fun r => upper (θ,r) d (b-u) b)
      (convexChart θ d b u).finish := by
  have hs := h.scene.interval (le_refl 50000) b
  obtain ⟨ha,hb⟩ := back_pin (a := 0) (b := b) h hs
    (by rw [abs_zero]; exact h.scene.angle.1.le)
  refine ha.four hb ?_
  intro r hr x hx
  have hd := h.scene.view hr
  exact back_upper hd (backward (b := b) h (hd.ray_bounds (b+u) (b+π)).1 hx) hu

theorem far_inner (h : Panel θ d u β w l) (hu : u ≤ π/2) (b : ℝ) :
    Four θ w l (concaveChart θ d b u)
      (fun r => lower (θ,r) d b (b+u)) (fun r => lower (θ,r) d (b-u) b)
      (concaveChart θ d b u).start := by
  have hs := h.scene.intersection (le_refl 50000) b
  obtain ⟨ha,hb⟩ := front_pin (c := 0) (b := b) h hs
    (by rw [abs_zero]; exact h.scene.angle.1.le)
  refine ha.four hb ?_
  intro r hr x hx
  have hd := h.scene.view hr
  exact front_lower hd (forward (b := b) h (hd.ray_bounds (b+u) b).1 hx) hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Shoulder
end
