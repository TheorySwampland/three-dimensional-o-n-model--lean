module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Ward.Correction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Ward.Effect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Mask.Surface
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pointwise Ward replacement in the original tilted law, including
the localized counterterm and the displaced tensor mask. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward

open Critical NonGaussian Filter MeasureTheory StatisticalMechanics Real Set
open Stress.Fixed
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Insertion (Frame PositiveSource CompactSource cut cut_mem cut_one cut_zero)
open Rigid.Special.Source.Insertion (bulk cov)
open scoped Topology

variable {F : Frame} {a : Velocity} {x y o : Point 2} {i : Fin 3}
    {f ω : Point 2 → ℝ} {B L D u v r M K H : ℝ}

open Equator.Quiet.Profile.Price (Paid)
open QFTInfra.LatticeMaximalCorrelation (shift_sub)
open Selection.Observation.Estimate.Discrete (Raw)
open Equator.Window.Ramp.Budget.Plan.Scale (State)
open Rigid.Special.Source.Insertion (point_bounded)

variable {ν : State} {g : Gauge F.ν B} {c : Costs F.ν}
    {U : Raw} {z : Site} {d b e A : ℝ} {X Y : Observable}

def counterValue (F : Frame) (a : Velocity) (u : ℝ) (f ω : Point 2 → ℝ) (z : Site) :=
  contactFactor F a u f ω (F.position z) • F.point (F.position z)

def counterFee (g : Gauge ν B) (D H L A ρ u : ℝ) :=
  contactBound B D H L A * ρ * (g.cost*u^(-(3/4:ℝ))) +
    contactBound B D H L A * (2*pointFee g*u^(1/4:ℝ))

theorem paid_counter (h : Slope F.ν H) (hc : |F.count u| ≤ L)
    (hf : Regular B D M f ω) (hd : 0 ≤ D) (hr : Fine F g u) (hu : F.ρ ≤ u^2)
    (ha : MotionBound a x (F.position z) F.ρ A) (hx : ‖x‖ ≤ F.ρ) :
    Paid (F.region z u) (F.site f)
      (contactFactor F a u f ω (x+F.position z) • F.point (x+F.position z) -
        counterValue F a u f ω z)
      (counterFee g D H L A F.ρ u) := by
  obtain ⟨hb,he⟩ := contact_factor h hc hf hd ha hx
  have hp := hr.point hx hf.source z
  rw [← Frame.point_shift] at hp
  exact paid_weight hp (point_offset hr hu hx hf.source z) hb he

theorem effect_eq (F : Frame) (a : Velocity) (u : ℝ) (f ω : Point 2 → ℝ) (x : Point 2) :
    f x • effect F a ω x =
      f x • action F a (F.count u) x - contactFactor F a u f ω x • F.point x := by
  funext σ
  simp only [effect,action,contactFactor,counter,Pi.smul_apply,smul_eq_mul,Pi.add_apply,
    Pi.sub_apply]
  ring

def replacementFee (g : Gauge ν B) (c : Costs ν) (L K J A H D u ρ r d : ℝ) :=
  B * (actionCost g c L K A u ρ r d + 3*(3*Mask.layerCost g c.H J A u r)) +
    counterFee g D H (c.first L) A ρ u

theorem replace (h : Contact F g c U u r d L K) (hb : Fine F g (u/128))
    (hf : Regular B D M f ω) (hd : 0 ≤ D) (hx : ‖x‖ ≤ F.ρ)
    {J : ℝ} (ht : Insertion.Entries (exp F.t) (u/128) J (Count.corrected (Selection.Speed.spacing F.t) U F.A))
    (ha : MotionBound a x (F.position z) F.ρ A) (hs : Slope F.ν H)
    (hv : ∀ j w, ‖w‖ ≤ 33*(u*exp F.t) → |a.field F (F.position z) j w| ≤ A) :
    let y := x + F.position z
    Paid (F.region z d) (F.site f)
      (f y • effect F a ω y -
        (f y • Mask.moved F U a u z f x - counterValue F a u f ω z))
      (replacementFee g c L K J A H D u F.ρ r d) := by
  intro y
  have hp := paid_scale (Mask.action_move h hb hf.source hx ht ha hv)
    (show |f y| ≤ B by rw [abs_of_nonneg (hf.range _).1]; exact (hf.range _).2)
  have hu := h.reach.place.aperture.1
  have hr := (c.needed_le hu h.reach.space).2
  have h₀ := hb.extend (by linarith only [hu] : u/128 ≤ u)
    (by linarith only [hr,h.reach.ready.small])
  have hh := (paid_counter hs h.laws.count.coefficient hf hd h₀
    h.laws.place.square ha hx).extend (F.region_mono z (hr.trans h.reach.grows))
  rw [smul_sub] at hp
  rw [effect_eq F a u,sub_sub_sub_comm]
  exact hp.sub hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end
