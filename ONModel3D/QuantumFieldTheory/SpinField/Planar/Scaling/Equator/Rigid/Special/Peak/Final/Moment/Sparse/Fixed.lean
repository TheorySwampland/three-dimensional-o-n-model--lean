module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Sparse.Distant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use the calibration aperture throughout the bounded intermediate range. -/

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

def base {ν : Construction.Mesh.Grid.Law} (S : Shell ν B g) (b t : ℝ) :=
  S.P.A * (64^4*g.cost*b^(-(3+(1:ℝ)))) * t^3

include s

theorem fixed_guard :
    Common F b ∧ prediction F.A (Count.inner (exp F.t) b) ≤
      64^4*g.cost*b^(-(3+(1:ℝ)))*a := by
  have hb := s.opening.unit
  have hl := s.aperture.trans (s.inner.trans s.small_sensor)
  have hu := (s.slice.chain S.T) b ⟨hl,hb.2⟩ b ⟨le_rfl,by linarith only [hb.1]⟩
  have hx := s.fixed.ready
  have hy := hx.extend hl (by linarith only [s.opening.small])
  obtain ⟨m,-⟩ := (hy.segment le_rfl le_rfl hy.small).fits le_rfl 0
    hu.prepared.scalar.bounded hu.prepared.inner_scalar
  refine ⟨⟨m,hu.prepared.scalar.bounded,hu.prepared.inner_scalar,hy.resolution,hb.1⟩,?_⟩
  have hu' : F.Transition S.T (1*b) (1*b) g.cost a q (g.c*M) := by simpa using hu
  simpa [mul_assoc,mul_left_comm,mul_comm] using (hu'.scalar_bound (μ := 1) hb ⟨one_pos,le_rfl⟩
    (s.small.2.trans (s.rate.trans s.margin.2))).le

theorem fixed_price (ht : 1 ≤ t) (hr : r ≤ t)
    (hk' : 0 ≤ K) (hk : base S b t ≤ K) (hH : 1 ≤ H) :
    S.P.A * prediction F.A (Count.inner (exp F.t) b) ≤ priceAt K H a (max 1 r) ε := by
  have hx := mul_le_mul_of_nonneg_left (fixed_guard s).2 S.P.wall.pos.le
  have he := s.margin.1
  have hv := s.slice.size
  have hp : (0:ℝ) < max 1 r := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  have ht' := zero_lt_one.trans_le ht
  have hu := pow_le_pow_left₀ hp.le (max_le ht hr) 3
  have hm := mul_nonneg S.P.wall.pos.le (prediction_nonneg F.A (Count.inner (exp F.t) b))
  unfold priceAt
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  calc
    _ ≤ base S b t * a := (mul_le_mul hx hu (by positivity) (hm.trans hx)).trans_eq
      (by unfold base; ring)
    _ ≤ K * a := mul_le_mul_of_nonneg_right hk hv.le
    _ ≤ _ := by
      have hH' := zero_le_one.trans hH
      exact le_trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hk' hH) hv.le)
        (le_mul_of_one_le_right (by positivity) (one_le_rpow (le_max_left ..) (by positivity)))

end Sparse

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
