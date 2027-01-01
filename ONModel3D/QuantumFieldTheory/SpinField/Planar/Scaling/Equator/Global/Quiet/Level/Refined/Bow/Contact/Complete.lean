module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Contact.Delay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Clip.Setup
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Wide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Pole
import Mathlib.Tactic.Linarith

/-! Complete the clipped comparison from the original circles
and shoulder data. Strict growth and both diameter estimates are
handled here, independently of the local shape at a contact. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Contact

open Metric Real Set
open Bow.Fan (Chart Sweep Wide Ends RimSet)
open Latitude (widths)

structure Parts (θ w l : ℝ) (g : Chart) (X Y : ℝ → Set ℂ) : Prop where
  support : ∀ r ∈ widths, RimSet w (X r) (Y r) (g.disk r)
  left : Ends constant θ w l g X
  right : Ends constant θ w l g Y
  both : Ends constant θ w l g (fun r => X r ∩ Y r)
  either : Ends constant θ w l g (fun r => X r ∪ Y r)

variable {X Y : ℝ → Set ℂ} {g : Chart} {θ d u β w l : ℝ}

namespace Panel

theorem complete (e : Panel θ d u β w l) (hv : Sweep 50000 β X Y g)
    (hm : Margin g) (hx : Buffer X) (hy : Buffer Y)
    (hr : ∀ r ∈ widths, ‖g.center r‖ ≤ 1/100 ∧ g.radius r ≤ 1/2)
    (hd : ∀ r ∈ widths, 100*l ≤ dist (g.start r) (g.finish r)) (hp : Parts θ w l g X Y) :
    Clip.Setup constant θ β w l g X Y := by
  have hs : l ≤ 1/100 := by linarith only [e.visible,e.scene.angle.2,pi_lt_four]
  refine ⟨by norm_num [constant],e.scene.base,⟨e.scene.positive,e.fits.lower⟩,e.fits.upper,hs,hv,
    ⟨hd,hp.support,?_,fun _ ha _ hb _ h h' => e.later hv hm hx hy ha hb h h',
      hp.left,hp.right,hp.both,hp.either⟩,hr⟩
  intro r ht
  rw [Chart.disk,mem_ball,dist_zero_left]
  linarith only [(hv.rim r ht).size.1,(hr r ht).1]

theorem long (e : Panel θ d u β w l) (hv : Sweep 50000 β X Y g)
    (hm : Margin g) (hx : Buffer X) (hy : Buffer Y)
    (hb : Wide θ g) (hp : Parts θ w l g X Y) :
    Clip.Setup constant θ β w l g X Y := by
  refine e.complete hv hm hx hy (fun _ hr => ⟨hb.small _ hr,(hb.size _ hr).2⟩) ?_ hp
  intro r hr
  rw [hb.diameter r hr]
  linarith only [(hb.size r hr).1,e.visible,e.scene.angle.2,pi_lt_four]

theorem short {t b : ℝ} {k : ℝ → ℝ} (e : Panel θ d (2*t) β w l)
    (hk : Fan.Crossing θ d t k) (hv : Sweep 50000 β X Y (Fan.notch θ d b t k))
    (hx : Buffer X) (hy : Buffer Y)
    (hp : Parts θ w l (Fan.notch θ d b t k) X Y) :
    Clip.Setup constant θ β w l (Fan.notch θ d b t k) X Y := by
  refine e.complete hv (notch_gain e.scene.base e.scene.turn b t k) hx hy ?_ ?_ hp
  · intro r hr
    have ha := e.scene.view hr
    dsimp only [Fan.notch]
    rw [ha.norm]
    exact ⟨by linarith only [ha.offset_bounds.2],by linarith only [ha.range.2]⟩
  intro r hr
  let p := (Fan.notch θ d b t k).start r
  let q := (Fan.notch θ d b t k).finish r
  have hs := Bow.sin_lower (show t ∈ Icc 0 (π/2) from
    ⟨e.scene.half_turn.1.le,e.scene.half_turn.2⟩)
  have ha : |Fan.across (q-p) b| ≤ dist p q := by
    rw [dist_comm,dist_eq_norm,← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _),
      sq_abs,← Fan.across_sq (q-p) b]
    exact le_add_of_nonneg_left (sq_nonneg _)
  unfold p q at ha
  rw [Fan.across_sub,Fan.finish_across,Fan.start_across,sub_neg_eq_add,← two_mul,abs_mul,
    abs_of_pos two_pos,abs_mul,abs_of_pos ((half_pos e.scene.half_turn.1).trans_le hs)] at ha
  linarith only [ha,e.visible,e.length,mul_le_mul (hk.bound r hr) hs
    (half_pos e.scene.half_turn.1).le (abs_nonneg _)]

end Panel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Contact
end
