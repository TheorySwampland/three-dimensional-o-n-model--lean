module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Shield.Packing
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Fit the product support inside the common wall while charging the two small regions independently. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation.Wall

open MeasureTheory Real Set Stress.Fixed NonGaussian
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift shift_zero)
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion
open Equator.Quiet.Profile.Price (Paid)
open Equator.Window.Ramp.Budget.Plan.Scale (leg)
open Selection.Observation.Estimate.Single (spin)

variable {F : Frame} {z : Site} {d r K M H : ℝ} {n : ℕ} {f : Point 2 → ℝ}
    {X Y : Observable}

theorem combine (hp : Shield.Packing K n) (hd : 1 ≤ d*exp F.t) (hd' : 0 < d)
    (hn : n ≤ ⌈8*d*exp F.t⌉₊) (hs : 10^7*d ≤ r) (hz : ‖F.position z‖ = r)
    (hf : 0 ≤ F.site f)
    (hx : Paid (F.region 0 d) (F.site f) X M) (hy : Paid (F.region z d) (F.site f) Y H) :
    Paid (F.region 0 r) (F.site f) (X*Y) (K*M*H) := by
  have ha := Strong.apart hd' hd (hs.trans_eq hz.symm)
  have he := hp.mul hn hf (F.origin_region d).subset ha hx hy
  rw [Frame.origin_region]
  refine he.extend (Finset.union_subset (Critical.Cut.box_subset ?_) ?_)
  · apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_mul,Nat.cast_ofNat]
    refine le_trans ?_ (Nat.le_ceil _)
    linarith only [hd,Nat.ceil_lt_add_one (by positivity : 0 ≤ 8*d*exp F.t),
      mul_le_mul_of_nonneg_right hs (exp_pos F.t).le]
  intro w hw
  have ht := (F.moved_iff z w _).mp hw
  have hh := dist_triangle (F.position w) (F.position z) 0
  rw [dist_zero_right,dist_zero_right,hz,F.position_norm w] at hh
  have hv := mul_le_mul_of_nonneg_right hh (exp_pos F.t).le
  rw [div_mul_cancel₀ _ (exp_pos _).ne',add_mul] at hv
  refine Critical.mem_box_norm.mpr (le_trans ?_ (Nat.le_ceil _))
  linarith only [hd,ht,hv,Nat.ceil_lt_add_one (by positivity : 0 ≤ 8*d*exp F.t),
    mul_le_mul_of_nonneg_right hs (exp_pos F.t).le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation.Wall
end
