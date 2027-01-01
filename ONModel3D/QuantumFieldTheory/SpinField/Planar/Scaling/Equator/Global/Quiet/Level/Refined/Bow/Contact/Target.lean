module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Contact.Complete
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Sector

/-! The contact data needed at a single angle. Endpoint pairs
are requested only at half angles up to a quadrant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Contact

open Real Set
open Bow.Fan (convexChart concaveChart pairChart notch plus minus)

structure Window (θ d u β w l b : ℝ) : Prop where
  outer : Parts θ w l (convexChart θ d b u)
    (fun r => upper (θ,r) d b (b+u)) (fun r => upper (θ,r) d (b-u) b)
  inner : Parts θ w l (concaveChart θ d b u)
    (fun r => lower (θ,r) d b (b+u)) (fun r => lower (θ,r) d (b-u) b)
  joined : Parts θ w l (convexChart θ d b u)
    (fun r => join (θ,r) d b (b+u)) (fun r => join (θ,r) d (b-u) b)
  met : Parts θ w l (concaveChart θ d b u)
    (fun r => cap (θ,r) d b ∩ cap (θ,r) d (b+u))
    (fun r => cap (θ,r) d (b-u) ∩ cap (θ,r) d b)
  pair : u ≤ π/2 → Parts θ w l (pairChart θ d b u)
    (fun r => cap (θ,r) d (b+u)) (fun r => cap (θ,r) d (b-u))
  plus : Parts θ w l (notch θ d b (u/2) (Fan.plus θ d b (u/2)))
    (fun r => cap (θ,r) d b) (fun r => join (θ,r) d (b-u) (b+u))
  minus : Parts θ w l (notch θ d b (u/2) (Fan.minus θ d b (u/2)))
    (fun r => cap (θ,r) d (b-u) ∩ cap (θ,r) d (b+u)) (fun r => cap (θ,r) d b)

def Target := ∀ θ d u β w l b, Panel θ d u β w l → Window θ d u β w l b

variable {θ d β w l t : ℝ}

theorem outer_short (p : Panel θ d (2*t) β w l) (b : ℝ)
    (h : Window θ d (2*t) β w l b) :
    Clip.Setup constant θ β w l (notch θ d b t (plus θ d b t))
      (fun r => cap (θ,r) d b) (fun r => join (θ,r) d (b-2*t) (b+2*t)) := by
  have ha := h.plus
  rw [mul_div_cancel_left₀ _ two_ne_zero] at ha
  have hc := single p.scene.base p.scene.turn
  exact p.short (Fan.plus_crossing p.scene.base p.scene.turn b t)
    (p.scene.outer_notch (by norm_num) b) (hc b) ((hc _).union (hc _)) ha

theorem inner_short (p : Panel θ d (2*t) β w l) (b : ℝ)
    (h : Window θ d (2*t) β w l b) :
    Clip.Setup constant θ β w l (notch θ d b t (minus θ d b t))
      (fun r => cap (θ,r) d (b-2*t) ∩ cap (θ,r) d (b+2*t)) (fun r => cap (θ,r) d b) := by
  have ha := h.minus
  rw [mul_div_cancel_left₀ _ two_ne_zero] at ha
  have hc := single p.scene.base p.scene.turn
  exact p.short (Fan.minus_crossing p.scene.base p.scene.turn b t)
    (p.scene.inner_notch (by norm_num) b) ((hc _).inter (hc _)) (hc b) ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Contact
end
