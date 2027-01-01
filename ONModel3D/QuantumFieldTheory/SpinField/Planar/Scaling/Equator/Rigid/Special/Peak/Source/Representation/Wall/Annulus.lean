module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Representation.Wall.Spin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Band.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The physical distance is itself an admissible exchange scale. The standard margin contains the two marks and reaches the exchange radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation.Wall

open MeasureTheory Real Set Stress.Fixed NonGaussian
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift shift_zero)
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion
open Equator.Window.Ramp.Budget.Plan.Scale (leg)
open Selection.Observation.Estimate.Single (spin)

open Equator.Quiet.Profile.Count (inner inner_bounds)
open Current.Lattice.Sector (box_real)
variable {F : Frame} {r u : ℝ} {z : Site}

def site (F : Frame) (z : Site) := F.A * shift z F.bare

theorem annulus_mem (hr : 128 ≤ r*exp F.t) (hz : ‖F.position z‖ = r) :
    -z ∈ Count.annulus (inner (exp F.t) r) := by
  rw [F.position_norm,div_eq_iff (exp_pos _).ne'] at hz
  rw [Count.mem_annulus,box_real,norm_neg,hz]
  push_cast
  obtain ⟨_,hu,hl⟩ := inner_bounds hr
  constructor <;> linarith only [hr,hu,hl]

theorem room (T : Rate F.ν) (hr : 128 ≤ r*exp F.t) (hu : T.margin*r ≤ u) :
    T.E.c * (4096*inner (exp F.t) r) ≤ inner (exp F.t) u := by
  apply Nat.le_floor
  push_cast
  have he := (inner_bounds hr).2.1
  rw [Rate.margin] at hu
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) T.E.c),
    mul_le_mul_of_nonneg_right hu (exp_pos F.t).le]

theorem site_support (T : Rate F.ν) (hr : 128 ≤ r*exp F.t) (hz : ‖F.position z‖ = r)
    (hs : DependsOn F.A (box (inner (exp F.t) r) : Set Site)) :
    DependsOn (site F z) (box (inner (exp F.t) (T.margin*r)) : Set Site) := by
  have hn := Frame.covers_margin hr T
  have hi : z ∈ box (inner (exp F.t) (T.margin*r)) := by
    have hh := box_real.mp (Count.mem_annulus.mp (annulus_mem hr hz)).1
    rw [norm_neg] at hh
    exact Critical.Cut.box_subset (by omega) (box_real.mpr hh)
  intro σ τ he
  rw [site,Pi.mul_apply,Pi.mul_apply]
  apply congrArg₂ (· * ·) ((hs.mono (Finset.coe_subset.mpr (Critical.Cut.box_subset
    (by omega : inner (exp F.t) r ≤ inner (exp F.t) (T.margin*r))))) he)
  simp only [Frame.bare,shift,Pi.smul_apply,spin,Function.comp_apply,
    QFTInfra.LatticeMaximalCorrelation.translate]
  have hz' : σ (z+0) = τ (z+0) := he (z+0) (by rw [add_zero]; exact hi)
  rw [hz']

theorem site_bound (T : Rate F.ν) (ht : 0 ≤ F.t) (hr : 128 ≤ r*exp F.t)
    (hz : ‖F.position z‖ = r) (hx : IsScalarProbe F.A)
    (hs : DependsOn F.A (box (inner (exp F.t) r) : Set Site))
    (hu : u ∈ Ioc (0:ℝ) 1) (hm : T.margin*r ≤ u) :
    prediction (site F z) (inner (exp F.t) u) ≤
      unit T * prediction F.A (inner (exp F.t) r) * u^(-(3/4:ℝ)) := by
  have hm' := room T hr hm
  have hu' : 128 ≤ u * exp F.t := by
    have hp : 0 ≤ r := (norm_nonneg _).trans_eq hz
    linarith only [hr,mul_le_mul_of_nonneg_right
      (le_trans (by linarith only [hp] : r ≤ 2*r) ((T.margin_mul hp).trans hm)) (exp_pos F.t).le]
  have he := spin_bound T.E (inner_bounds hr).1 hm' hx hs (annulus_mem hr hz)
  have ha := amp_pos F.ν F.t
  rw [site,show shift z F.bare = (amp F.ν F.t)⁻¹ • shift z (spin 0) from rfl,
    mul_smul_comm,prediction_smul,abs_of_pos (inv_pos.mpr ha)]
  have hp := mul_nonneg (rate_pos T.E).le (prediction_nonneg F.A (inner (exp F.t) r))
  refine (mul_le_mul_of_nonneg_left he (inv_pos.mpr ha).le).trans ?_
  convert mul_le_mul_of_nonneg_left (T.inner_leg ht hu hu') hp using 1 <;>
    simp only [unit,div_eq_mul_inv] <;> ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation.Wall
end
