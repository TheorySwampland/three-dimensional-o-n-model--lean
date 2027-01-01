module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Sparse.Plan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Remove the insertion at either mark, away from the microscopic regime. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Stress.Fixed NonGaussian
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion
open Equator.Quiet.Profile.Insertion.Frame
open Equator.Quiet.Profile.Price (Paid Packing Hole)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift shift_zero)
open Rigid.Special.Source.Distant (Dose trial)
open Rigid.Special.Source.Insertion (mean_sub)
open Frame.Shell (δ)

namespace Sparse

variable {F : Frame} {g : Primitive.Control} {B d r u v w b M C a q l σ K H G x : ℝ}
    {z : Site} {f k ω : Point 2 → ℝ} {P : Pricing F.ν B} {T : Rate F.ν}
    {S : Shell F.ν B g} {p p' : Hole}


variable {U D p R E t n ε A : ℝ} {W : Source.Lattice.Window}

variable (s : Fee.Stage F S W M a q p D l b U ε)
    (h : Plan S b U ε t K) (y : Range F S f ω a d H r)

include s h y

theorem long (ht : t ≤ r) (hw : r ≤ 8*W.L) {j : Site} (hj : ‖F.position j‖ ≤ 2*r)
    (hu : u ∈ Icc l W.u) :
    Paid (F.region j (r/10^7)) (F.site f)
      (F.insert u j f ω - F.mask (r/10^8) j f (shift j F.A))
      (d*costAt K H a (max 1 r) ε) := by
  have hr := h.start.trans ht
  have hk : 1 ≤ r := by linarith only [hr]
  have hd := volume y
  rw [max_eq_right hk] at hd
  have hp := charge s.cap s.toPacket s.control s.unit s.opening s.enough s.small_sensor
    s.margin le_rfl s.rate h.second hr hw y.size hd y.source
    (fun _ he => field y hj (by linarith only [he])) (y.slope _ hj)
    y.height (y.count _ hj) hu
  refine hp.mono ?_
  rw [costAt,max_eq_right hk,show d*(K*H*a*r^(2*ε)) = K*H*a*d*r^(2*ε) by ring]
  exact mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le hk (by linarith only [s.margin.1]))
    (by have := h.size; have := y.height; have := y.size.1; have := s.slice.size; positivity)

theorem short (hr : 0 < r) {j : Site} (hj : ‖F.position j‖ ≤ 2*r) (hu : u ∈ Icc l W.u) :
    Paid (F.region j (S.T.margin*b)) (F.site f)
      (F.insert u j f ω - F.mask b j f (shift j F.A))
      (d*costAt K H a (max 1 r) ε) := by
  have he := Source.Distant.small s.slice s.fixed.ready s.opening.small rfl
    (by linarith only [s.opening.inner]) S.holder s.fixed.slow S.edge S.edge_pos
    ⟨hu.1,hu.2.trans s.small_sensor⟩ s.cap y.source y.size
    (fun _ hy => field y hj (by linarith only [hr,hy])) (y.slope _ hj) y.height (y.count _ hj)
  have hk : Source.Distant.localCost S.P S.T g.cost S.K S.σ b (S.T.margin*b) ≤ K :=
    (le_abs_self _).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans h.second)
  have ha := s.slice.size
  have hh := y.height
  have hd := y.size.1
  have hm := h.size
  refine he.mono ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk (zero_le_one.trans hh)) ha.le)
      hd.le).trans ?_)
  rw [costAt,mul_comm d,mul_right_comm (K*H*a) _ d]
  exact le_mul_of_one_le_right (by positivity)
    (one_le_rpow (le_max_left ..) (by linarith only [s.margin.1]))

end Sparse

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
