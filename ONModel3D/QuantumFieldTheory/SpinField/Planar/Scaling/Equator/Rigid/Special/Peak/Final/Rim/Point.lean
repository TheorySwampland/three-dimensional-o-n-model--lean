module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Phase.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Point.Pair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Two point sensors at large separation. Move the first
to a site within one lattice cell before applying the joint
price in the two disjoint boxes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Source.Motion Source.Insertion
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Rim

variable {F : Frame} {w : Window} {u t s : ℝ} {W ω b : Point 2 → ℝ}

open Equator.Quiet.Profile.Insertion (PositiveSource Pricing)
open Source.Representation
open Source.Lattice (siteAt)
variable {f g : Point 2 → ℝ} {x y : Point 2} {B C D K : ℝ} {n : ℕ}

open QFTInfra.LatticeMaximalCorrelation (shift)
open Equator.Quiet.Profile.Transport

def Separated (F : Frame) (B K : ℝ) :=
  ∀ f, Continuous f → PositiveSource f B → ∀ x y, 2000000 ≤ ‖x-y‖ →
    |cov F f (F.point x) (F.point y)| ≤ K

theorem shifted (F : Frame) (z : Site) (hf : PositiveSource f B) (hc : Continuous f) :
    PositiveSource (Phase.translate F z f) B := by
  have hk := hf.compact.comp_homeomorph (Homeomorph.addRight (F.position z))
  exact ⟨⟨(hc.comp (continuous_id.add continuous_const)).integrable_of_hasCompactSupport hk,hk⟩,
    fun x => hf.range _⟩

theorem translate (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (z : Site) (hf : PositiveSource f B) (hc : Continuous f) (x y : Point 2) :
    cov F f (F.point x) (F.point y) =
      cov F (Phase.translate F z f) (F.point (x-F.position z)) (F.point (y-F.position z)) := by
  have hw := (Frame.covered_weight hρ (shifted F z hf hc).toCompactSource).1
  have h (x : Point 2) : F.point x = shift z (F.point (x-F.position z)) := by
    rw [← F.point_shift,sub_add_cancel]
  have ha := point_bounded hρ (x-F.position z)
  have hb := point_bounded hρ (y-F.position z)
  unfold cov
  conv_lhs => rw [h x,h y,show shift z _ * shift z _ =
    shift z (F.point (x-F.position z)*F.point (y-F.position z)) from rfl]
  rw [Phase.mean (Y := F.point (x-F.position z)*F.point (y-F.position z)) hν z f (ha.mul hb).1 hw,Phase.mean hν z f ha.1 hw,Phase.mean hν z f hb.1 hw]

theorem separated {P : Pricing F.ν B} (h : Single.Points F P C)
    (hs : Equator.Quiet.Profile.Shield.Separation D n) (hn : (n:ℝ) ≤ F.ρ * exp F.t) :
    Separated F B (D*(Wall.pointFee P C/(1/8))*(Wall.pointFee P C/(1/8))) := by
  intro f hc hf x y hxy
  let z := siteAt F x
  let a := x-F.position z
  let b := y-F.position z
  let j := siteAt F b
  have hρ := h.ready.smooth
  have ha : ‖a‖ ≤ F.ρ := h.offset x
  have hb : ‖b-F.position j‖ ≤ F.ρ := h.offset b
  have hh : 10000000*(1/8) ≤ ‖F.position j‖ := by
    have he : ‖a-b‖ = ‖x-y‖ := by unfold a b; rw [sub_sub_sub_cancel_right]
    linarith only [he,hxy,ha,hb,h.size,norm_sub_le a b,norm_le_norm_add_norm_sub' b (F.position j)]
  have hd : 2*P.U*F.ρ ≤ 1/8 := by linarith only [h.ready.small]
  have hr := mul_le_mul_of_nonneg_right
    (show F.ρ ≤ 1/8 by linarith only [hd,mul_le_mul_of_nonneg_right P.spin.size hρ.le,hρ])
    (exp_pos F.t).le
  have hg := shifted F z hf hc
  have hm := Frame.pairing P.free hρ hg.toCompactSource hg.nonneg hs
    (hn.trans hr) (h.ready.large.trans hr) hh
  rw [translate P.free hρ z hf hc]
  exact hm.cov (h.paid hg (z := 0) (by simpa [F.position_zero] using ha) hd (by norm_num))
    (h.paid hg hb hd (by norm_num))

end Rim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
