module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Chart.Gain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Chart.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A logarithmic perturbation on one unit ball retains the full gain and the spatial decay. -/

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


variable {t y A : ℝ}

namespace Shape

variable (s : Shape B ρ L c ω) (r : Range B ρ L c x m)
include s r

theorem span {p q : Point 2} (hd : dist p q ≤ 1)
    (hy : y ∈ uIcc (Unit.lengths B ω p) (Unit.lengths B ω q)) :
    -log ρ + 2*log (depth (q-c)) ≤ log (exp 10 * allowance L) + y := by
  have he := s.oscillation r p q hd
  have hs := (abs_le.mp he).1
  have ht := rpow_le_one dist_nonneg hd (by norm_num : (0:ℝ) ≤ 1/8)
  have hj := allowance_one r.size
  rw [log_mul (exp_pos _).ne' (zero_lt_one.trans_le hj).ne',log_exp]
  rcases min_le_iff.mp hy.1 with h|h <;> linarith only [s.growth r q,ht,h,hs]

theorem slope (hν : IsFreeBoundaryState betaChi ν) (hK : scalePrice ν K)
    (hA : ∀ u, |codim ν u| ≤ A) (t : ℝ) {p q : Point 2} (hd : dist p q ≤ 1) :
    |gain ν t (exp (Unit.lengths B ω p)) - gain ν t (exp (Unit.lengths B ω q))| ≤
      A * (K^2 * (exp 10 * allowance L)^3 * ρ^(9/4:ℝ) * decay (q-c)) *
        (10 * dist p q^(1/8:ℝ)) := by
  have hc := (abs_nonneg _).trans (hA 0)
  have hl := one_le_mul_of_one_le_of_one_le (one_le_exp (by norm_num : (0:ℝ) ≤ 10))
    (allowance_one r.size)
  have hf (u : ℝ) := Source.Insertion.gain_hasDerivAt_exp hν t u
  have he (u : ℝ) (hu : u ∈ uIcc (Unit.lengths B ω p) (Unit.lengths B ω q)) :
      ‖-codim ν (t+u) * gain ν t (exp u)‖ ≤
        A * (K^2 * (exp 10 * allowance L)^3 * ρ^(9/4:ℝ) * decay (q-c)) := by
    rw [Real.norm_eq_abs,abs_mul,abs_neg,abs_of_pos (gain_pos (exp_pos u))]
    exact mul_le_mul (hA _) (gain_upper hK hl r.unit (s.span r hd hu) t)
      (gain_pos (exp_pos u)).le hc
  have hm := (convex_uIcc (Unit.lengths B ω p) (Unit.lengths B ω q)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ => (hf u).hasDerivWithinAt) he right_mem_uIcc left_mem_uIcc
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at hm
  have hj := zero_lt_one.trans_le hl
  have hy := decay_pos (q-c)
  have hr := r.unit.1
  exact hm.trans (mul_le_mul_of_nonneg_left (s.oscillation r p q hd) (by positivity))

end Shape

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
