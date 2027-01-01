module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Real.Near
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Keep the subtracted local mass outside the scalar test. A point inside the hole then eliminates the entire unpriced scalar product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Single

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Insertion (cov drive bulk)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (CompactSource PositiveSource Pricing Rate)
open Price (Paid Hole)
open Source.Expansion (Schedule affine Series)
open scoped Classical

variable {F : Frame} {B C D K M H L U X₀ A a u v d q b r l γ t ε : ℝ}
    {f g ω : Point 2 → ℝ} {x y : Point 2} {z : Site} {P : Pricing F.ν B}
    {Y X : Observable} {I : Finset Site}

open Equator.Quiet.Profile.Transport
open Source.Representation
open Source.Lattice (siteAt)
open Equator.Quiet.Profile.Insertion (expense)
open StatisticalMechanics
open QFTInfra.LatticeMaximalCorrelation (shift shift_zero)
open Equator.Quiet.Profile.Insertion (cut_mem cut_one cut_zero)
open Source
open Source.Representation.Wall (width δ μ span)
variable {s : Schedule F.ν B} {n m k : ℕ} {E J η : ℝ}

def read (F : Frame) (u : ℝ) (f ω : Point 2 → ℝ) (θ : ℝ) (X : Observable) :=
  F.mean f (F.insert u 0 f ω * X) - θ * F.mean f (bulk F u 0 f * X)

theorem left_eq (F : Frame) (u : ℝ) (f ω : Point 2 → ℝ) :
    read F u f ω 0 1 = F.one u 0 f ω := by rw [read,zero_mul,sub_zero,mul_one]; rfl

theorem leg_eq (F : Frame) (u : ℝ) (f ω : Point 2 → ℝ) (x : Point 2) :
    legMean F u f ω x =
      read F u f ω (cut u x) (F.point x) - F.one u 0 f ω * F.mean f (F.point x) := by
  rw [legMean,cov,read,Frame.one,sub_right_comm]

theorem read_eq (hρ : 0 < F.ρ) (ha : IsBoundedObservable F.A)
    (hf : CompactSource f) (hx : IsBoundedObservable X) (u θ : ℝ) (ω : Point 2 → ℝ) :
    read F u f ω θ X =
      (1-θ) * F.mean f (bulk F u 0 f * X) -
      F.correction u 0 ω * f 0 * F.mean f (F.point 0 * X) := by
  have hb : IsBoundedObservable (bulk F u 0 f) := by
    have hg := hf.removed F u 0
    rw [bulk_eq,Frame.mask]
    exact ha.mul (Frame.covered_weight hρ ⟨hg.integrable.neg,hg.compact.neg⟩)
  rw [read,Source.Insertion.insert_eq,Frame.position_zero,sub_mul,smul_mul_assoc,
    Source.Insertion.mean_sub (X := bulk F u 0 f * X)
      (Y := (F.correction u 0 ω * f 0) • (F.point 0*X)) (Frame.covered_weight hρ hf)
      (hb.mul hx) (((Source.Insertion.point_bounded hρ 0).mul hx).smul _),
    Source.Insertion.mean_smul]
  ring

def weight (u : ℝ) (x : Point 2) := 1 + shape u x

theorem weight_one (hu : 0 < u) (x : Point 2) : 1 ≤ weight u x := by
  unfold weight shape
  exact le_add_of_nonneg_right (by positivity)

theorem weight_sq (hu : 0 < u) (x : Point 2) :
    1 + ‖x‖^(-(2:ℝ)) ≤ weight u x :=
  add_le_add le_rfl (le_add_of_nonneg_left (by positivity))

theorem weight_cube (hu : 0 < u) (hx : u ≤ ‖x‖) (hr : ‖x‖ ≤ 2*r) :
    r^(-(3:ℝ)) ≤ 64 * weight u x := by
  have hp : 0 < (‖x‖+u)/4 := by positivity
  refine (rpow_le_rpow_of_nonpos hp (by linarith only [hx,hr] :
    (‖x‖+u)/4 ≤ r) (by norm_num : -(3:ℝ) ≤ 0)).trans ?_
  rw [div_rpow (by positivity) (by norm_num),rpow_neg (by norm_num : (0:ℝ) ≤ 4),
    div_inv_eq_mul,show (4:ℝ)^(3:ℝ) = 64 by norm_cast,mul_comm]
  exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right (by positivity :
    0 ≤ ‖x‖^(-(2:ℝ)))).trans (le_add_of_nonneg_left zero_le_one)) (by norm_num)

theorem weight_small (hu : 0 < u) (hx : 1 ≤ ‖x‖) : weight u x ≤ 3 := by
  have h₁ := rpow_le_one_of_one_le_of_nonpos
    (hx.trans (le_add_of_nonneg_right hu.le)) (by norm_num : -(3:ℝ) ≤ 0)
  have h₂ := rpow_le_one_of_one_le_of_nonpos hx (by norm_num : -(2:ℝ) ≤ 0)
  unfold weight shape
  linarith only [h₁,h₂]

theorem weight_le (hu : 0 < u) (_he : 1 ≤ E) (hx : x ≠ 0) (hd : ‖x‖ ≤ 2*E) :
    weight u x ≤ (4*E^2+1)*shape u x := by
  have ha := norm_pos_iff.mpr hx
  have hs : ‖x‖^(-(2:ℝ)) ≤ shape u x := le_add_of_nonneg_left (by positivity)
  rw [add_mul,one_mul]
  refine add_le_add ?_ le_rfl
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 4*E^2))
  rw [rpow_neg ha.le,show ‖x‖^(2:ℝ) = ‖x‖^2 by norm_cast,← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  nlinarith only [pow_le_pow_left₀ ha.le hd 2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Single
end
