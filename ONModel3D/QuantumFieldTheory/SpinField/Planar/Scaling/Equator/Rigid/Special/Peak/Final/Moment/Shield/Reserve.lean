module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Shield.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Shield.Placement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The larger wall encloses the product envelope with room for the lattice smoothing of the field. A perturbation outside the common ball vanishes there. -/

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
open Stress.Fixed.Construction.Response (mesh)
open Critical.Interaction hiding radius
open Rigid.Special (primaryLaws)
open Stress.Fixed.Gap.Report (unit)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {ℱ O : Set (FieldLaw 2)} {m N : ℕ} {b C W A r D : ℝ} {F : Frame}
    {x c : Point 2} {f g : Point 2 → ℝ}
variable {z : Site} {l K U ε : ℝ} {n : ℕ} {X Y : Observable}

open StatisticalMechanics

theorem common_side (hs : Wall F f f 0 (2000000*r) r ε)
    (hr : 1 ≤ r) (hw : W = 100000000*r^2) (hz : ‖F.position z‖ ≤ 1000000*r)
    (hl : Small F l) (hρ : 0 < F.ρ) (ht : F.ρ + exp (-F.t) ≤ 2)
    (he : ∀ y, ‖y‖ ≤ W/4 → g y = f y) :
    ∃ t R d, Screen F f t R d ε ∧ Opposite t R d (F.site (g-f)) (envelope F z l) := by
  obtain ⟨t,R,d,ht',hR,hd,hf,_⟩ := hs
  refine ⟨-t,R,d,hf,Or.inl ⟨near_move ht' hR (fun i hi => ?_),fun i hi => ?_⟩⟩
  · rcases close_envelope hl.positive hl.many hl.tiny hi with hu|hu
    · linarith only [hr,hu]
    have h₁ := dist_triangle (F.position i) (F.position z) 0
    rw [dist_zero_right (F.position z)] at h₁
    linarith only [hr,hu,h₁,hz]
  rw [moved,neg_neg]
  refine Frame.site_eq_zero hρ fun y hy => ?_
  rw [Pi.sub_apply,he y,sub_self]
  have h₁ := le_of_mul_le_mul_right
    (((F.moved_iff ..).mp ((mem_move t i).mpr hi)).trans hd) (exp_pos _)
  rw [← dist_zero_right y]
  nlinarith only [hr,h₁,ht',hw,hy,ht,dist_triangle_left y 0 (F.position (t+i)),
    dist_triangle (F.position (t+i)) (F.position t) 0]

theorem distant (h : Field F f f 0) (hl : Small F l) (hr : 1 ≤ r)
    (hs : Wall F f f 0 16 r ε) (hz : 1000000*r ≤ ‖F.position z‖) (hc : ε ≤ C) :
    F.Pairing f z l l C := by
  have hh := (by_origin h hl hr hs (show 100*r < ‖F.position z‖ by linarith only [hr,hz])).1
  refine ⟨h.free,h.smooth,h.first,h.nonneg,?_⟩
  intro X Y M N hx hy
  exact (hh.cov hx hy).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hx.nonneg) hy.nonneg)

theorem width_price (K C : ℝ) (m : ℕ) (hr : 0 < r) (hw : W = 100000000*r^2) :
    (K+2)*(C/r^(2*m)) = ((K+2)*C*100000000^m)/W^m := by
  have hp : 0 < W := by rw [hw]; positivity
  rw [eq_div_iff (pow_pos hp _).ne',hw,mul_pow,← pow_mul,← mul_div_assoc,
    ← mul_assoc,mul_right_comm,div_mul_cancel₀ _ (pow_pos hr _).ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Shelter
end
