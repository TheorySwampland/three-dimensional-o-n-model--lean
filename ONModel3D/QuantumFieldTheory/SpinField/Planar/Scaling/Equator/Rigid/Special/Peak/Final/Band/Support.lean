module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Band.Density
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Active chart centers remain in a compact annulus
whose radii cost fixed powers of the aperture. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Filter MeasureTheory Real Set Metric
open Source.Motion
open QFTInfra.Foundation (Point)
open Optics (Moderate)
open scoped Topology

namespace Band

namespace Chart

variable (p : Chart) {x y : Point 2}

def active (p : Chart) (y : Point 2) :=
  Source.Cap.window p.n (atPoint p.s (p.x y)) ≠ 0

theorem cutoff (h : Source.Cap.window p.n (atPoint p.s x) ≠ 0) : D p.s x ≤ p.R := by
  have he := right_ne_zero_of_mul h
  have hk := (lt_of_not_ge fun hx => he (Source.Cap.gate_zero hx)).le
  rw [Source.Cap.opposite_origin,quadratic_atPoint p.pos.le,exp_neg,← D] at hk
  exact (inv_le_inv₀ p.large (D_pos p.pos.le x)).mp hk

theorem compact (h : Source.Cap.window p.n (atPoint p.s x) ≠ 0) : ‖x‖ ≤ 2*p.R := by
  have hd := p.cutoff h
  have hp := p.pos
  have hr := p.large
  have hi : Q p.s x ≤ p.R := (le_add_of_nonneg_left zero_le_one).trans hd
  have hs : Source.quadratic x ≤ p.R*p.R := by
    refine le_trans ?_ (mul_le_mul p.inverse hi (Q_nonneg hp.le _) hr.le)
    rw [Q,inv_mul_cancel_left₀ hp.ne']
  refine le_of_sq_le_sq ?_ (by positivity)
  linarith only [Source.Lattice.quadratic_lower x,hs]

theorem inner (h : Source.Cap.window p.n (atPoint p.s x) ≠ 0) :
    1 ≤ p.R^2 * ‖x‖ := by
  have hp := Source.Lattice.active_gap (zero_le_one.trans p.deep) le_rfl h
  rw [atPoint,norm_smul,norm_neg,Real.norm_of_nonneg (sqrt_nonneg _),exp_neg] at hp
  have he : √p.s ≤ p.R := sqrt_le_iff.mpr ⟨p.large.le,p.curve.2.trans
    (by rw [sq]; exact le_mul_of_one_le_right p.large.le p.one)⟩
  rw [sq,mul_assoc]
  exact (inv_le_iff_one_le_mul₀' p.large).mp
    (hp.le.trans (mul_le_mul_of_nonneg_right he (norm_nonneg _)))

theorem unit_time : exp p.t ≤ 3 :=
  (exp_le_exp.mpr p.shift.2).trans exp_one_lt_three.le

theorem J_le (h : Source.Cap.window p.n (atPoint p.s x) ≠ 0) :
    J p.s x p.u ≤ p.R :=
  (div_le_self (D_pos p.pos.le _).le (le_add_of_nonneg_right
    (mul_nonneg p.path.1 (Q_nonneg p.pos.le x)))).trans (p.cutoff h)

theorem band (h : p.active y) : 1 ≤ p.R^2 * ‖y‖ ∧ ‖y‖ ≤ 6*p.R^2 := by
  have hr := p.large
  have ht := J_pos p.pos.le (p.x y) p.path.1
  refine ⟨(p.inner h).trans (mul_le_mul_of_nonneg_left (p.x_bound y) (sq_nonneg _)),?_⟩
  have he : moving p.t p.s (p.x y) p.u = y := moving_original p.t p.pos.le p.path y
  conv_lhs => rw [← he,moving,norm_smul,norm_neg,Real.norm_of_nonneg
    (mul_pos (exp_pos _) ht).le]
  exact (mul_le_mul (mul_le_mul p.unit_time (p.J_le h) ht.le (by norm_num))
    (p.compact h) (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem nearby {z : Point 2} (h : p.active z) (hy : ‖y-z‖ ≤ 1) : p.domain y := by
  have h₁ := norm_le_norm_add_norm_sub z y
  rw [norm_sub_rev] at h₁
  unfold domain
  linarith only [h₁,hy,(p.band h).2,one_le_pow₀ (n := 2) p.one]

end Chart

end Band

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
