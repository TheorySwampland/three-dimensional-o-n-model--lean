module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum.Strength
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Higher.Amount
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Mark.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Endpoint.Wall
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Panel.Envelope
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! The high moment of a separated inner dipole stays bounded in the original magnetic unit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress
open Stress.Fixed (Observable IsBoundedObservable)
open Detect (Row)
open NonGaussian (betaChi)
open NonGaussian.Bridge.Arm (readCharge)
open Length.Weak (level level_pos level_sq)
open Heat (cosine)
open Truncate (Strong high high_nonneg)
open Truncate.IR (response shiftedRead)
open scoped Topology

variable {β C B N D δ ε : ℝ} {μ : Collision.State} {a b x y z : Site}
    {R r T n J k : ℕ} {l : Observable → ℝ}

open QFTInfra.LatticeMaximalCorrelation (exists_dist_eq_coord)
open Panel (pair_larger)

theorem high_pair (hβ : 0 ≤ β) (hR : 2*r+1 ≤ R) (hx : x ∈ box r) (hy : y ∈ box r) :
    high β 128 (cosine (dipole x y)) R ≤ pairCost β r x y := by
  have hm := Higher.amount_pair (r := R) hβ
    (Cut.box_subset (by omega) hx) (Cut.box_subset (by omega) hy)
  exact (Higher.high_part β (dipole x y) R 0).trans
    (hm.trans (pair_larger hβ hR ⟨x,hx⟩ ⟨y,hy⟩))

theorem pair_separated (hb : β ∈ Set.Ioc 0 betaChi) (hn : 1 ≤ n) (hr : n ≤ r)
    (hA : reach β n ≤ C * level β n) (hg : (n:ℝ) ≤ ‖x-y‖) :
    pairCost β r x y ≤ (pointDecayConstant + 2*C^2) * level β n ^ 2 := by
  have he := free_regular hb
  have hm : NonGaussian.twoPoint (XY.freeState β) (x-y) ≤ Critical.Drop.axial (XY.freeState β) n := by
    obtain ⟨i,hi⟩ := exists_dist_eq_coord (x-y) 0
    rw [dist_zero_right,Pi.zero_apply,Int.cast_zero,sub_zero,← Int.cast_abs,
      Int.abs_eq_natAbs,Int.cast_natCast] at hi
    rw [hi] at hg
    exact (he.le_axial (x-y) i).trans (he.axial_antitone (Nat.cast_le.mp hg))
  have hd : reach β r ≤ reach β n :=
    Dose.arm_antitone hb.1.le (Cut.box_subset (by omega)) (mem_box_norm.mpr (by simp))
  rw [pairCost,add_mul]
  refine add_le_add (hm.trans ?_) ?_
  · rw [level_sq hb]
    exact Record.Axis.regular_upper he hn
  have hh := pow_le_pow_left₀ (reach_nonneg hb.1.le r) (hd.trans hA) 2
  rw [mul_pow] at hh
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hh zero_le_two

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}

theorem inner_price (b : Insertion.Base ν S hS p) :
    ∃ A > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n, ∀ β μ, Row β μ →
      ∀ r R : ℕ, n ≤ r → 2*r+1 ≤ R → ∀ x ∈ box r, ∀ y ∈ box r, (n:ℝ) ≤ ‖x-y‖ →
      (probeUnit ν S p (reciprocal n hn)).val^2 * high β 128 (cosine (dipole x y)) R ≤ A := by
  obtain ⟨A,hA,ha⟩ := Mark.scale_bound b (by decide : 0 < (1:ℕ))
  obtain ⟨C,_,hc⟩ := Infrared.Endpoint.arm_level Current.bounded_twist
  have hp := pointDecayConstant_pos
  refine ⟨(pointDecayConstant + 2*C^2)*A,by positivity,?_⟩
  filter_upwards [ha,eventually_ge_atTop 2] with n hi h hn β μ hμ r R hr hR x hx y hy hg
  have hb := Length.in_band hμ.band
  have hm := (high_pair hμ.pos.le hR hx hy).trans
    (pair_separated hb hn hr (hc β hb n h) hg)
  refine (mul_le_mul_of_nonneg_left hm (sq_nonneg _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hi hn _ _ hμ n hn le_rfl (by omega)) (by positivity)

theorem lower_strength {U A : ℝ} (hA : 0 < A) (hC : 0 ≤ C) (hl : Strong β 128 l R C)
    (hR : 2*r+1 ≤ R) (hx : x ∈ box r) (hy : y ∈ box r)
    (hh : U^2 * high β 128 (cosine (dipole x y)) R ≤ A)
    (hv : D ≤ |U^2 * l (cosine (dipole x y))|) :
    D / A ≤ strength β l R := by
  obtain ⟨hn,hs⟩ := strength_attained hC hl
  have ht := hs _ (cosine (dipole x y)).continuous ((dipole_local hx hy).mono hR |>.part 0)
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)] at hv
  rw [div_le_iff₀ hA]
  refine (hv.trans (mul_le_mul_of_nonneg_left ht (sq_nonneg _))).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hh hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum
