module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Distance.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Distance.Sum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The off-center estimate for the far tail does not require a lower bound on the center distance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame PositiveSource dyadicCost)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Equator.Quiet.Profile (Primitive)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Insertion (coefficient)
open Asymmetric (Decay vacuum)

namespace Distance

variable {F : Frame} {g : Primitive.Control} {B d r u v w b M C a q l σ K H G x : ℝ}
    {z : Site} {f k ω : Point 2 → ℝ}
    {S : Shell F.ν B g} {W : Window} {c : Point 2}
    {A D R X L t p ε δ β : ℝ} {J : Site → ℝ} {i : Fin 3}


variable {ν : Construction.Mesh.Grid.Law} {η U j N T C₀ K₀ : ℝ}


def Bound (F : Frame) (W : Window) (f ω : Point 2 → ℝ) (c : Point 2) (a H X β : ℝ) :=
  (X ≤ depth c → ∀ J : Site → ℝ, Suitable F 1 c J → ∀ i : Fin 3,
    |centered F W f ω J i| ≤ X*H^2*a^2*depth c^(-3-β)) ∧
  (∀ J : Site → ℝ, (∀ z, |J z| ≤ 1) →
    (∀ z, J z ≠ 0 → X*depth c ≤ ‖F.position z‖) → ∀ i : Fin 3,
      |centered F W f ω J i| ≤ X*H^2*a^2*depth c^(-3-β))

theorem Bound.mono (h : Bound F W f ω c a H X β) (hx : X ≤ t) :
    Bound F W f ω c a H t β := by
  have hh := depth_pos c
  have hi : X*H^2*a^2*depth c^(-3-β) ≤ t*H^2*a^2*depth c^(-3-β) := by gcongr
  exact ⟨fun ht J hj i => (h.1 (hx.trans ht) J hj i).trans hi,
    fun J hj he i => (h.2 J hj (fun z hz =>
      (mul_le_mul_of_nonneg_right hx hh.le).trans (he z hz)) i).trans hi⟩

variable (e : Costs F W a B σ δ ε A t X) (y : Field F W ω c a H β)
include e y

theorem late (hf : PositiveSource f B) (hs : Decay σ A c f)
    (hw : W.v ≤ W.u) (ht : 0 ≤ F.t) (hL : 0 < W.L)
    (hβ : 2*β ≤ δ) (hj : ∀ z, |J z| ≤ 1)
    (hr : ∀ z, J z ≠ 0 → t*depth c ≤ ‖F.position z‖) (i : Fin 3) :
    |centered F W f ω J i| ≤ charge β (16*X)*H^2*a^2*depth c^(-3-β) := by
  let Y z := F.pair W.u W.v z f ω - vacuum F z
  let V z := if J z = 0 then 0 else Y z
  have hx := e.large
  have hh (z) (hz : ‖F.position z‖ ≤ 4*W.L) :
      ‖F.position z‖ * |V z| ≤ 16*X*a^2*H^2*fee β (depth c) (depth (F.position z-c)) := by
    have hp := fee_pos β (depth_one c) (depth_one (F.position z-c))
    unfold V
    split
    · rw [abs_zero,mul_zero]; positivity
    rename_i h
    have he := hr z h
    have hm := (le_mul_of_one_le_left (depth_pos c).le e.range).trans he
    obtain ⟨hH,h₀,h₁⟩ := y.stage hz
    have hu := e.direct hf hs z hz he _ hH h₀ h₁ W.u ⟨hw,le_rfl⟩ W.v ⟨le_rfl,hw⟩
    have hd := first (F.position z) c

    have hg := away e.band hβ (depth_one c) (depth_one (F.position z-c)) hm
      (by linarith only [hd,hm])
      (by positivity : 0 ≤ X*a^2*(scale (depth c) (depth (F.position z-c)) H (2*β))^2) hu
    refine hg.trans_eq (Eq.trans ?_ (scale_power (X := 16*X) (a := a)
      (H := H) (β := β) (depth_one c) (depth_one (F.position z-c))))
    rw [scaled,fee_comm]
    ring
  have hv := integrate ht hL hj (by positivity) y.small.1 hh i
  refine le_trans (le_of_eq ?_) (hv.trans_eq (by unfold charge; ring))
  unfold centered
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  unfold V Y
  split
  · rename_i h
    rw [h,zero_mul,zero_mul,zero_mul]
  rfl

end Distance

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
