module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Ring.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Tight
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A physical sensor window supplies all the relative bounds for
the angular estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Radial

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open Source.Motion
open Source.Gate (width width_pos)
open scoped Topology

variable {t s u R q a b r L : ℝ} {x : Point 2}

open Critical NonGaussian Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_one cut_zero cut_smooth)
open Source.Lattice (Window probe active_gap)

namespace Data

variable {d : Data} {C K ε D : ℝ} {m : ℕ}

structure Windowed (d : Data) (M : ℝ) : Prop where
  deep : 1000 ≤ d.n
  inside : 10*d.n ≤ M
  curve : d.s ∈ Icc (exp (-d.n)) (exp d.n)
  small : d.h ≤ exp (-(4*d.n))

namespace Windowed

variable {M : ℝ} (h : Windowed d M)
include h

theorem nonneg : 0 ≤ d.n := by linarith only [h.deep]

theorem positive : 0 < d.s := (exp_pos _).trans_le h.curve.1

theorem large : 1000 ≤ exp d.n :=
  (show 1000 ≤ d.n+1 by linarith only [h.deep]).trans (add_one_le_exp _)

theorem lower_root : exp (-d.n) ≤ √d.s := by
  have he := exp_le_one_iff.mpr (neg_nonpos.mpr h.nonneg)
  exact (le_sqrt_of_sq_le (by rw [sq]; exact
    (mul_le_of_le_one_right (exp_pos _).le he).trans h.curve.1))

theorem upper_root : √d.s ≤ exp d.n :=
  sqrt_le_iff.mpr ⟨(exp_pos _).le,h.curve.2.trans (by
    rw [sq]; exact le_mul_of_one_le_right (exp_pos _).le (one_le_exp h.nonneg))⟩

theorem width_lower : exp (-d.n) ≤ Source.Gate.width d.s := by
  apply le_min (exp_le_one_iff.mpr (neg_nonpos.mpr h.nonneg))
  rw [exp_neg]
  exact (inv_le_inv₀ (exp_pos _) (sqrt_pos.mpr h.positive)).mpr h.upper_root

theorem gap : d.h ≤ exp (-d.n) :=
  h.small.trans (exp_le_exp.mpr (by linarith only [h.nonneg]))

theorem narrow (hh : 0 < d.h) : Narrow d.s d.h := by
  have hs := h.small
  have hn := h.nonneg
  have he := h.large
  have hd : 1000 * d.h ≤ exp (-d.n)*exp (-d.n) := by
    refine (mul_le_mul he hs hh.le (exp_pos _).le).trans ?_
    rw [← exp_add,← exp_add,exp_le_exp]
    linarith only [hn]
  have hu := exp_le_one_iff.mpr (neg_nonpos.mpr hn)
  refine ⟨hh,?_,hd.trans (mul_le_mul h.width_lower h.lower_root
    (exp_pos _).le (width_pos h.positive).le)⟩
  linarith only [hh,hd,mul_le_of_le_one_right (exp_pos (-d.n)).le hu,hu]

theorem fit (ht : d.t ∈ Icc (0:ℝ) 1) (hr : R ≤ 10*d.upper) (hx : ‖x‖ ≤ 20*R) :
    (panel d.t d.s u R d.h x).Band (exp (3*d.n)) := by
  have hn := h.nonneg
  have hs : exp d.n ≤ exp (3*d.n) := exp_le_exp.mpr (by linarith only [hn])
  have he := exp_pos d.n
  refine ⟨one_le_exp (by positivity),ht,⟨?_,h.curve.2.trans hs⟩,?_⟩
  · change (exp (3*d.n))⁻¹ ≤ d.s
    rw [← exp_neg]
    exact (exp_le_exp.mpr (by linarith only [hn])).trans h.curve.1
  change ‖x‖ ≤ exp (3*d.n)
  have hu : d.upper ≤ 2*exp d.n*exp d.n := by
    rw [upper,div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hv := h.lower_root
    rw [exp_neg] at hv
    exact (inv_le_comm₀ (sqrt_pos.mpr h.positive) he).mpr hv
  rw [show 3*d.n = d.n+d.n+d.n by ring,exp_add,exp_add]
  linarith only [hu,hr,hx,sq_pos_of_pos he,
    mul_le_mul_of_nonneg_right h.large (sq_nonneg (exp d.n))]

theorem room : log (exp 1*(1+exp (3*d.n)^3)) ≤ M := by
  have hv := one_le_exp (show 0 ≤ 3*d.n by linarith only [h.nonneg])
  have he := one_le_pow₀ hv (n := 3)
  have ht : 1+exp (3*d.n)^3 ≤ exp 1 * exp (3*d.n)^3 := by
    linarith only [he,mul_le_mul_of_nonneg_right (add_one_le_exp 1) (pow_pos (exp_pos (3*d.n)) 3).le]
  apply (log_le_log (by positivity) (mul_le_mul_of_nonneg_left ht (exp_pos _).le)).trans
  rw [log_mul (exp_pos _).ne' (by positivity),log_mul (exp_pos _).ne' (by positivity),
    log_pow,log_exp,log_exp]
  norm_num
  linarith only [h.deep,h.inside]

end Windowed
end Data
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Radial
end
