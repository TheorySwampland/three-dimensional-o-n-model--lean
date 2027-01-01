module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Shoulder.Common
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Shoulder.Far

/-! Orient the two sweeps on either side of the common
meridian. The same local description applies when the opposite
endpoint is the centre of a second half turn. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Shoulder

open Real Set Metric
open Terminal (sign)
open Latitude (widths)
open Bow.Fan (Chart across convexChart concaveChart)
open Bow.Contact (Panel)

variable {θ d u β w l b : ℝ} {g : Chart} {X Y : ℝ → Set ℂ} {p : ℝ → ℂ}

theorem Pin.upper_switch (h : Pin θ d u β w l g X Y p b) (he : OnRay true p b) :
    Switch true true θ d b l p (fun r => upper (θ,r) d b (b+u)) ∧
    Switch true false θ d b l p (fun r => upper (θ,r) d (b-u) b) := by
  refine ⟨fun r hr x hx => outer_right (h.panel.scene.view hr) (h.front he hr hx),?_⟩
  intro r hr x hx
  simp only [Terminal.sign,Bool.false_eq_true,ite_false,ite_true,neg_nonneg,neg_nonpos]
  exact outer_left (h.panel.scene.view hr) (h.front he hr hx)

theorem Pin.lower_switch (h : Pin θ d u β w l g X Y p b) (he : OnRay false p b) :
    Switch false false θ d b l p (fun r => lower (θ,r) d b (b+u)) ∧
    Switch false true θ d b l p (fun r => lower (θ,r) d (b-u) b) := by
  refine ⟨?_,fun r hr x hx => inner_left (h.panel.scene.view hr) (h.back he hr hx)⟩
  intro r hr x hx
  simp only [Terminal.sign,Bool.false_eq_true,ite_false,neg_nonneg,neg_nonpos]
  exact inner_right (h.panel.scene.view hr) (h.back he hr hx)

theorem near_outer (h : Panel θ d u β w l) (b : ℝ) :
    Four θ w l (convexChart θ d b u)
      (fun r => upper (θ,r) d b (b+u)) (fun r => upper (θ,r) d (b-u) b)
      (convexChart θ d b u).start := by
  have hp := convex_pin h (h.scene.interval (le_refl 50000) b)
  have he : OnRay true (convexChart θ d b u).start b :=
    fun _ hr => ⟨_,((h.scene.view hr).ray_bounds (b+0) b).1,rfl⟩
  obtain ⟨hx,hy⟩ := hp.upper_switch he
  exact hp.outer_four he hx hy

theorem near_inner (h : Panel θ d u β w l) (b : ℝ) :
    Four θ w l (concaveChart θ d b u)
      (fun r => lower (θ,r) d b (b+u)) (fun r => lower (θ,r) d (b-u) b)
      (concaveChart θ d b u).finish := by
  have hp := concave_pin h (h.scene.intersection (le_refl 50000) b)
  have he : OnRay false (concaveChart θ d b u).finish b :=
    fun _ hr => ⟨_,((h.scene.view hr).ray_bounds (b+0) (b+π)).1,rfl⟩
  obtain ⟨hx,hy⟩ := hp.lower_switch he
  exact hp.inner_four he hx hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Shoulder
end
