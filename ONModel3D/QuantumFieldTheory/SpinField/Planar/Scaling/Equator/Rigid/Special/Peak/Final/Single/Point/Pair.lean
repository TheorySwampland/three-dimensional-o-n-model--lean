module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Point.Power
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A point pair uses disjoint prediction boxes until the separation reaches the smoothing scale. At that scale the absolute moment estimate has the same price. -/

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

namespace Points

variable {n : ℕ}

def wall (P : Pricing ν B) := 2*10^8*P.U

def pairCost (P : Pricing ν B) (C N : ℝ) :=
  (2*64^2*2*C)*(wall P)^2 + (N+1)*(10^8*Wall.pointFee P C)^2

theorem wall_pos (P : Pricing ν B) : 0 < wall P := by
  unfold wall
  linarith only [P.spin.size]

theorem pair_pos (P : Pricing ν B) (hC : 0 < C) (hD : 0 ≤ D) :
    0 < pairCost P C D := by
  have hu := wall_pos P
  unfold pairCost
  positivity

theorem pair (h : Points F P C) (hs : Shield.Separation D n)
    (hn : (n:ℝ) ≤ F.ρ * exp F.t) (hf : PositiveSource f B) (hx : x ≠ 0) :
    |F.mean f (F.point 0 * F.point x)| ≤ pairCost P C D * (1 + ‖x‖^(-(2:ℝ))) := by
  have hr := h.ready.smooth
  have hC := h.positive
  have hD := hs.pos
  have hp := h.fee_pos
  have hu := norm_pos_iff.mpr hx
  have hW := wall_pos P
  rw [show -(2:ℝ) = -((2:ℕ):ℝ) by norm_num,rpow_neg hu.le,rpow_natCast]
  rcases le_or_gt ‖x‖ (wall P*F.ρ) with ha|ha
  · have he : 1/F.ρ ≤ wall P / ‖x‖ := (div_le_div_iff₀ hr hu).mpr (by simpa using ha)
    refine (h.pair_direct hf _ _).trans ?_
    calc
      _ = (2*64^2*2*C)*(1/F.ρ)^2 := by norm_num [price]; ring
      _ ≤ (2*64^2*2*C)*(wall P / ‖x‖)^2 := by gcongr
      _ = (2*64^2*2*C)*(wall P)^2 * (‖x‖^2)⁻¹ := by rw [div_pow]; ring
      _ ≤ _ := mul_le_mul (le_add_of_nonneg_right (by positivity))
        (le_add_of_nonneg_left zero_le_one) (by positivity) (pair_pos P hC hD.le).le
  let d := min (1/8) (‖x‖/10^8)
  have hv := mul_le_mul_of_nonneg_right P.spin.size hr.le
  have hd : 2*P.U*F.ρ ≤ d := by
    unfold d
    unfold wall at ha
    exact le_min (by linarith only [h.ready.small]) (by linarith only [ha,hv,hr])
  have hl : 8*d ≤ 1 := by unfold d; linarith only [min_le_left (1/8) (‖x‖/10^8)]
  have hδ : F.ρ ≤ d := by linarith only [hv,hd,hr]
  have ha' := (abs_norm_sub_norm_le x (F.position (siteAt F x))).trans (h.offset x)
  have hz : 10000000*d ≤ ‖F.position (siteAt F x)‖ := by
    unfold d at hδ ⊢
    linarith only [hδ,(abs_le.mp ha').2,min_le_right (1/8) (‖x‖/10^8),hr]
  have he := mul_le_mul_of_nonneg_right hδ (exp_pos F.t).le
  have hm := Frame.pairing P.free hr hf.toCompactSource hf.nonneg hs (hn.trans he)
    (h.ready.large.trans he) hz
  have h₁ := h.paid hf (z := 0) (x := 0) (by simpa [Frame.position_zero] using hr.le) hd hl
  have h₂ := h.paid hf (h.offset x) hd hl
  refine (hm.joint h₁ h₂).trans ?_
  have hi : (1/d)^2 ≤ (10^8)^2*(1 + (‖x‖^2)⁻¹) := by
    unfold d
    rcases min_choice (1/8) (‖x‖/10^8) with h|h
    · rw [h]
      linarith only [show 0 ≤ (‖x‖^2)⁻¹ by positivity]
    rw [h,one_div,inv_div,div_pow]
    exact by rw [div_eq_mul_inv]; gcongr; exact le_add_of_nonneg_left zero_le_one
  calc
    _ = (D+1)*(Wall.pointFee P C)^2*(1/d)^2 := by ring
    _ ≤ (D+1)*(Wall.pointFee P C)^2*((10^8)^2*(1 + (‖x‖^2)⁻¹)) := by gcongr
    _ = (D+1)*(10^8*Wall.pointFee P C)^2*(1 + (‖x‖^2)⁻¹) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)

end Points

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Single
end
