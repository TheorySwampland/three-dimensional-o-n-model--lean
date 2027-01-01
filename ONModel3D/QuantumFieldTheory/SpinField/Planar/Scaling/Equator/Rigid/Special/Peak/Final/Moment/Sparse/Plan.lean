module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Sparse.Fixed
import Mathlib.Tactic.Linarith

/-! Record a weak field up to the edge of the common aperture. -/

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


structure Plan {ν : Construction.Mesh.Grid.Law} (S : Shell ν B g) (b U ε t K : ℝ) : Prop where
  size : 1 ≤ K
  start : 10^10 ≤ t
  turn : g.cost*10^33 ≤ t^ε
  wall : S.P.A ≤ K
  first : base S b t ≤ K
  second : totalCost S b U ε ≤ K
  gap : 10^7*(8*S.W)*(S.T.margin*b) ≤ 1

def outer {ν : Construction.Mesh.Grid.Law} (S : Shell ν B g) (r : ℝ) :=
  8*S.W*max 1 r

structure Range (F : Frame) {B : ℝ} {g : Primitive.Control} (S : Shell F.ν B g)
    (f ω : Point 2 → ℝ) (a d H r : ℝ) : Prop where
  source : PositiveSource f B
  size : d ∈ Ioc (0:ℝ) 1
  bound : d * (outer S r)^3 ≤ 1
  height : 1 ≤ H
  inside : ∀ y, ‖y‖ ≤ outer S r → f y ≤ d
  slope : ∀ j : Site, ‖F.position j‖ ≤ 2*r → ∀ y, dist y (F.position j) ≤ 1 →
    |f y - f (F.position j)| ≤ d*dist y (F.position j)^S.σ
  count : ∀ j : Site, ‖F.position j‖ ≤ 2*r → |F.correction 1 j ω| ≤ H*a

variable (s : Fee.Stage F S W M a q p D l b U ε)
    (h : Plan S b U ε t K) (y : Range F S f ω a d H r)

theorem bound_outer {ν : Construction.Mesh.Grid.Law} (S : Shell ν B g) (r : ℝ) :
    10 + 4*max 1 r ≤ outer S r ∧ 4*(S.W*r) ≤ outer S r := by
  have hv := mul_le_mul_of_nonneg_right S.wide.2
    (zero_le_one.trans (le_max_left 1 r))
  have hw := mul_le_mul_of_nonneg_left (le_max_right 1 r)
    (by linarith only [S.wide.2] : 0 ≤ S.W)
  unfold outer
  constructor <;> linarith only [hv,hw,le_max_left 1 r]

include y

theorem volume : d*(max 1 r)^3 ≤ 1 := by
  have he := pow_le_pow_left₀ (zero_le_one.trans (le_max_left 1 r))
    (by linarith only [(bound_outer S r).1,le_max_left 1 r] : max 1 r ≤ outer S r) 3
  exact (mul_le_mul_of_nonneg_left he y.size.1.le).trans y.bound

theorem field {j : Site} (hj : ‖F.position j‖ ≤ 2*r)
    {x : Point 2} (hx : dist x (F.position j) ≤ 4 + r/10^5) : f x ≤ d := by
  apply y.inside
  rw [← dist_zero_right]
  refine (dist_triangle x (F.position j) 0).trans ?_
  rw [dist_zero_right]
  linarith only [hx,hj,(bound_outer S r).1,le_max_right 1 r,le_max_left 1 r]

end Sparse

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
