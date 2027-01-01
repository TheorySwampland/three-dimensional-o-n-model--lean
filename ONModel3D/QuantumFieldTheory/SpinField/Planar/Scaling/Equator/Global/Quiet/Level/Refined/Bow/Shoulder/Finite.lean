module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Shoulder.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Shoulder.Cross

/-! The discrete joins and meets agree locally either with
the common central cap or with the two separate endpoint caps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Shoulder

open Real Set Metric
open Latitude (widths)
open Bow.Fan (convexChart concaveChart)
open Bow.Contact (Panel Parts)

variable {θ d u w l β : ℝ}

theorem joined (h : Panel θ d u β w l) (b : ℝ) :
    Parts θ w l (convexChart θ d b u)
      (fun r => join (θ,r) d b (b+u)) (fun r => join (θ,r) d (b-u) b) := by
  have hs := h.scene.endpoints (le_refl 50000) b
  have hp := convex_pin h hs
  obtain ⟨ha,hb⟩ := back_pin (a := 0) (b := b) h hs
    (by rw [abs_zero]; exact h.scene.angle.1.le)
  refine parts (fun _ => h.joined_rim b) (hp.four hp ?_) (ha.four hb ?_)
  · intro r hr x hx
    have hd := h.scene.view hr
    have hx' := forward (b := b) h (hd.ray_bounds (b+0) b).1 hx
    obtain ⟨he,hf⟩ := front_order hd hx'
    exact ⟨⟨fun hy => hy.elim id he,Or.inl⟩,⟨fun hy => hy.elim hf id,Or.inr⟩⟩
  intro r hr x hx
  have hd := h.scene.view hr
  have hx' := backward (b := b) h (hd.ray_bounds (b+u) (b+π)).1 hx
  obtain ⟨he,hf⟩ := back_order hd hx'
  exact ⟨⟨fun hy => hy.elim he id,Or.inr⟩,⟨fun hy => hy.elim id hf,Or.inl⟩⟩

theorem met (h : Panel θ d u β w l) (b : ℝ) :
    Parts θ w l (concaveChart θ d b u)
      (fun r => cap (θ,r) d b ∩ cap (θ,r) d (b+u))
      (fun r => cap (θ,r) d (b-u) ∩ cap (θ,r) d b) := by
  have hs := h.scene.meet_ends (le_refl 50000) b
  have hp := concave_pin h hs
  obtain ⟨ha,hb⟩ := front_pin (c := 0) (b := b) h hs
    (by rw [abs_zero]; exact h.scene.angle.1.le)
  refine parts (fun _ => h.met_rim b) (ha.four hb ?_) (hp.four hp ?_)
  · intro r hr x hx
    have hd := h.scene.view hr
    have hx' := forward (b := b) h (hd.ray_bounds (b+u) b).1 hx
    obtain ⟨he,hf⟩ := front_order hd hx'
    exact ⟨⟨fun hy => hy.2,fun hy => ⟨he hy,hy⟩⟩,⟨fun hy => hy.1,fun hy => ⟨hy,hf hy⟩⟩⟩
  intro r hr x hx
  have hd := h.scene.view hr
  have hx' := backward (b := b) h (hd.ray_bounds (b+0) (b+π)).1 hx
  obtain ⟨he,hf⟩ := back_order hd hx'
  exact ⟨⟨fun hy => hy.1,fun hy => ⟨hy,he hy⟩⟩,⟨fun hy => hy.2,fun hy => ⟨hf hy,hy⟩⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Shoulder
end
