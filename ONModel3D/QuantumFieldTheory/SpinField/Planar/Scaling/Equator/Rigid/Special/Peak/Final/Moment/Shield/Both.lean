module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Shield.Wall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! If the two marked sites lie on the same side of a screen opposite the sensor, their product envelope lies there too. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Shelter

open Filter MeasureTheory Real Critical NonGaussian Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame CompactSource)
open Equator.Quiet.Profile.Price (Paid)
open QFTInfra.Foundation (Point)
open Source.Cloud (leg)
open Source.Insertion (cov)
open scoped Classical
open StatisticalMechanics
open Equator.Quiet.Profile.Price (Charged mean weight)


variable {Ω D I J : Finset Site} {a v : ℝ} {X Y : Observable} {M N ε : ℝ}
    {R d : ℕ} {t : Site}
variable {F : Frame} {f g : Point 2 → ℝ}
variable {z : Site} {x : Point 2} {ω : Point 2 → ℝ} {u w b l U K : ℝ} {n : ℕ}
variable {A r W : ℝ} {p : Point 2}

theorem joint_origin (h : Field F f g x) (hl : Small F l) (hr : 1 ≤ r)
    (hs : Wall F f g 0 (128*r) r ε) (hz : ‖F.position z‖ ≤ 100*r)
    (hx : 10000*r^2 ≤ 1 + ‖x‖) : Joint F z x f g l ε := by
  obtain ⟨t,R,d,ht,hR,hd,hf,_⟩ := hs
  have h₁ := dist_triangle_left 0 x (F.position z)
  rw [dist_zero_left,dist_zero_right] at h₁
  refine ⟨by nlinarith only [hx,hr],by nlinarith only [hx,hr,hz,h₁],-t,R,d,hf,
    Or.inl ⟨near_move ht hR (fun i hi => ?_),increase_outside h.smooth h.fine h.localize ht hd ?_⟩⟩
  · rcases close_envelope hl.positive hl.many hl.tiny hi with hu|hu
    · linarith only [hr,hu]
    have he := dist_triangle (F.position i) (F.position z) 0
    rw [dist_zero_right (F.position z)] at he
    linarith only [hr,hu,he,hz]
  rw [dist_zero_left]
  nlinarith only [hr,hx]

theorem joint_sensor (h : Field F f g x) (hl : Small F l) (hr : 1 ≤ r)
    (hs : Wall F f g x 16 r ε) (hz : 100*r < dist (F.position z) x)
    (hx : 10000*r^2 ≤ 1 + ‖x‖) : Joint F z x f g l ε := by
  obtain ⟨t,R,d,ht,hR,hd,hf,_⟩ := hs
  have h₀ : 4 * exp F.t ≤ R :=
    (mul_le_mul_of_nonneg_right (by norm_num : (4:ℝ) ≤ 16) (exp_pos _).le).trans hR
  refine ⟨by nlinarith only [hx,hr],by linarith only [hz,hr],-t,R,d,hf,
    Or.inr ⟨far_move ht hd (fun i hi => ?_),increase_inside h.smooth h.fine h.localize ht h₀⟩⟩
  rcases close_envelope hl.positive hl.many hl.tiny hi with hu|hu
  · have he := dist_triangle_left 0 x (F.position i)
    rw [dist_zero_left] at he
    nlinarith only [hr,hu,he,hx]
  linarith only [hr,hz,hu,dist_triangle_left (F.position z) x (F.position i)]

theorem dichotomy (h : Field F f g x) (hl : Small F l) (hr : 1 ≤ r)
    (hx : 10000*r^2 ≤ 1 + ‖x‖) (hp : p = 0 ∨ p = x)
    (h₁ : Wall F f g p 16 r ε) (h₂ : Wall F f g p (128*r) r ε) :
    Split F z f g l ε ∨ Joint F z x f g l ε := by
  rcases hp with hp|hp <;> subst p
  · rcases le_or_gt ‖F.position z‖ (100*r) with hz|hz
    · exact Or.inr (joint_origin h hl hr h₂ hz hx)
    exact Or.inl (by_origin h hl hr h₁ hz)
  rcases le_or_gt (dist (F.position z) x) (100*r) with hz|hz
  · exact Or.inl (by_sensor h hl hr h₂ hz hx)
  exact Or.inr (joint_sensor h hl hr h₁ hz hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Shelter
end
