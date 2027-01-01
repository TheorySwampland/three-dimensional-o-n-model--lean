module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Ring.Telescope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Ring.Integral
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A summable envelope for the two absolute spatial tails, uniform
in the angular threshold. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Radial

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open Source.Motion
open Source.Gate (width width_pos)
open scoped Topology

variable {t s u h R q a b r L : ℝ} {x : Point 2}

open Critical NonGaussian Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_one cut_zero cut_smooth)
open Source.Lattice (Window probe active_gap)

namespace Data

variable {d : Data} {C K ε D : ℝ} {m : ℕ}

def ratio := (2:ℝ)^(-(1/4:ℝ))

theorem ratio_pos : 0 < ratio := by unfold ratio; positivity

theorem ratio_lt : ratio < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ) < 2) (by norm_num)

theorem inner_decay (hs : 0 < s) (j : ℕ) :
    decay (length s (small s j)) = ratio^j := by
  have hw := width_pos hs
  have hh : length s (small s j) = ((2:ℝ)^j)⁻¹ := by rw [length,small]; field_simp
  rw [hh,decay,ite_eq_left (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)),
    Real.inv_rpow (by positivity),← Real.rpow_neg (by positivity),ratio,
    ← Real.rpow_natCast_mul zero_le_two,← Real.rpow_mul_natCast zero_le_two,mul_comm]

theorem outer_decay (hs : 0 < s) (j : ℕ) :
    decay (length s (large s (j+1))) = ratio^(j+1) := by
  have hw := width_pos hs
  have hh : length s (large s (j+1)) = (2:ℝ)^(j+1) := by rw [length,large]; field_simp
  have hh' : 1 < (2:ℝ)^(j+1) := one_lt_pow₀ (by norm_num) (by omega)
  rw [hh,decay,ite_eq_right hh'.not_ge,ratio,← Real.rpow_natCast_mul zero_le_two,
    ← Real.rpow_mul_natCast zero_le_two,mul_comm]

theorem shell_estimate :
    ∃ D > (0:ℝ), ∀ {d : Data}, d.Valid →
      ∀ {C K ε a : ℝ} {m}, 1 ≤ C → 1 ≤ K → 0 < ε → d.ready C K ε a m →
      ∀ j : ℕ, |d.shell j| ≤ D*rate d.s C K a * ratio^j := by
  obtain ⟨H,hH,hh⟩ := estimate
  refine ⟨2*H,mul_pos two_pos hH,?_⟩
  intro d e C K ε a m hc hk hε hd j
  have hu := hh e hc hk hε hd
  have hp := width_pos e.curve
  have hl := hu (large d.s (j+1)) (by unfold large; positivity)
  have hr := hu (small d.s j) (by unfold small; positivity)
  rw [outer_decay e.curve] at hl
  rw [inner_decay e.curve] at hr
  have h₀ := rate_nonneg e.curve hc hk a
  have hi : ratio^(j+1) ≤ ratio^j := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg ratio_pos.le j) ratio_lt.le
  unfold shell
  refine (abs_add_le ..).trans ?_
  linarith only [hl,hr,mul_le_mul_of_nonneg_left hi (mul_nonneg hH.le h₀)]

theorem remainder (e : d.Valid) {A : ℝ} (ha : 0 ≤ A)
    (hb : ∀ j : ℕ, |d.shell j| ≤ A * ratio^j) (N : ℕ) :
    |d.value - ∑ j ∈ Finset.range N, d.shell j| ≤ A*ratio^N/(1-ratio) := by
  obtain ⟨M,he,hm⟩ := ((eventual e).and (eventually_ge_atTop N)).exists
  let k := M-N
  have hmk : M = N+k := by unfold k; omega
  rw [he,hmk,Finset.sum_range_add,add_sub_cancel_left]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i _ => hb (N+i)).trans ?_)
  simp only [pow_add,← mul_assoc,← Finset.mul_sum]
  rw [div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg ha (pow_nonneg ratio_pos.le _))
  have hs := summable_geometric_of_lt_one ratio_pos.le ratio_lt
  exact (hs.sum_le_tsum _ (fun i _ => pow_nonneg ratio_pos.le i)).trans_eq
    (tsum_geometric_of_lt_one ratio_pos.le ratio_lt)

end Data
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Radial
end
