module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Chart.Level
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Keep the small amplitude factor and the spatial decay simultaneously in the magnetic window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut kernel)
open QFTInfra.Foundation (Point radius)
open Source.Lattice (Window scalePrice)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {F : Frame} {B ρ L m K : ℝ}
    {c x : Point 2} {ω g : Point 2 → ℝ}


variable {A t y : ℝ} {p : Point 2}

def decay (p : Point 2) := depth p ^ (-(17/4:ℝ))

theorem decay_pos (p : Point 2) : 0 < decay p :=
  rpow_pos_of_pos (depth_pos p) _

theorem gain_upper (h : scalePrice ν K) (ha : 1 ≤ A)
    (hr : ρ ∈ Ioc (0:ℝ) 1) (hy : -log ρ + 2*log (depth p) ≤ log A + y) (t : ℝ) :
    gain ν t (exp y) ≤ K^2 * A^3 * ρ^(9/4:ℝ) * decay p := by
  have hi := zero_lt_one.trans_le ha
  have hm := log_nonpos hr.1.le hr.2
  have hp := log_nonneg (depth_one p)
  have hA := log_nonneg ha
  have he : 0 ≤ log A+y := by linarith only [hy,hm,hp]
  rw [gain,log_exp]
  refine (mul_le_mul_of_nonneg_left (h.amplitude ha he t)
    (by positivity : 0 ≤ (exp y ^ 3)⁻¹)).trans ?_
  rw [mul_left_comm]
  simp only [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [show A^3 = exp (3*log A) by rw [mul_comm,exp_mul,exp_log hi]; norm_cast,
    decay,rpow_def_of_pos hr.1,rpow_def_of_pos (depth_pos _),← exp_mul_natCast,
    ← exp_neg,← exp_add,← exp_add,← exp_add,exp_le_exp]
  push_cast
  linarith only [hy,hA,hp]

def allowance (L : ℝ) := exp 1 * (8*L^2)

theorem allowance_one (h : 1 ≤ L) : 1 ≤ allowance L := by
  exact one_le_mul_of_one_le_of_one_le (one_le_exp zero_le_one)
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ h))

namespace Shape

variable (s : Shape B ρ L c ω) (r : Range B ρ L c x m)
include s r

theorem growth (z : Point 2) :
    -log ρ + 2*log (depth (z-c)) ≤ log (allowance L) + Unit.lengths B ω z := by
  have hp := zero_lt_one.trans_le r.size
  have hs := (abs_le.mp (s.local_height r.positive z)).1
  have hu := log_le_log (pow_pos (depth_pos (z-c)) 2) (contour_lower r.size (z-c))
  rw [log_pow,Nat.cast_ofNat,log_mul (by positivity)
    (zero_lt_one.trans_le (contour_one ..)).ne'] at hu
  rw [allowance,log_mul (exp_pos _).ne' (by positivity),log_exp]
  linarith only [hu,hs]

theorem price (h : scalePrice ν K) (t : ℝ) (z : Point 2) :
    gain ν t (exp (Unit.lengths B ω z)) ≤
      K^2 * (allowance L)^3 * ρ^(9/4:ℝ) * decay (z-c) :=
  gain_upper h (allowance_one r.size) r.unit (s.growth r z) t

theorem uniform (h : scalePrice ν K) (t : ℝ) (z : Point 2) :
    gain ν t (exp (Unit.lengths B ω z)) ≤ K^2 * (exp 1)^3 * ρ^(9/4:ℝ) := by
  have hh : -log ρ + 2*log (depth 0) ≤ log (exp 1) + Unit.lengths B ω z := by
    rw [log_exp,depth,norm_zero,add_zero,log_one]
    linarith only [(s.length_bound r z).1]
  simpa only [decay,depth,norm_zero,add_zero,one_rpow,mul_one] using
    gain_upper h (one_le_exp zero_le_one) r.unit hh t

end Shape

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
