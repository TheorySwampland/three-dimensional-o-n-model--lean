module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Low.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Ring.Tail
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Both dyadic series converge with the same geometric ratio.
The physical angular cutoff makes both identities exact after
finitely many terms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open Source.Motion
open Raw.Radial (Data)
open scoped Topology

variable {d : Data} {u R ℓ : ℝ} {x v : Point 2}


variable {s τ Y Z k a H D C J K ε A A' : ℝ} {m : ℕ}
open Raw.Radial (Variables speed length amount reserve budget)
open Raw.Radial.Data (rate decay)

variable {q r L W : ℝ}
variable {M B T : ℝ} {d' : Data}

def ratio := (2:ℝ)^(-(1/16:ℝ))

theorem ratio_pos : 0 < ratio := by unfold ratio; positivity

theorem ratio_lt : ratio < 1 :=
  rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ) < 2) (by norm_num)

theorem tail_pow (j : ℕ) :
    tail ((2:ℝ)^j) = ratio^j := by
  rw [tail_large (one_le_pow₀ one_le_two),ratio,
    ← Real.rpow_natCast_mul zero_le_two,← Real.rpow_mul_natCast zero_le_two,mul_comm]

theorem tail_inv (j : ℕ) :
    tail (1/(2:ℝ)^j) = ratio^j := by
  rw [one_div,tail,ite_eq_left (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)),
    Real.inv_rpow (by positivity),← Real.rpow_neg (by positivity),ratio,
    ← Real.rpow_natCast_mul zero_le_two,← Real.rpow_mul_natCast zero_le_two,mul_comm]

theorem shell (e : d.Valid) (f : d'.Valid) (hd : d.s ≤ 1) (hf : d'.s ≤ 1) (ha : 0 ≤ A)
    (hc : ∀ R > (0:ℝ), |d.band R/d.s - d'.band R/d'.s| ≤ A*tail R)
    (j : ℕ) : |d.shell j/d.s - d'.shell j/d'.s| ≤ 2*A*ratio^j := by
  have h₁ := hc (2^(j+1)) (by positivity)
  have h₂ := hc (1/2^j) (by positivity)
  rw [tail_pow] at h₁
  rw [tail_inv] at h₂
  have hi : ratio^(j+1) ≤ ratio^j := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg ratio_pos.le j) ratio_lt.le
  simp only [Data.shell,Data.large,Data.small,width_one e.curve hd,width_one f.curve hf,
    one_mul,add_div]
  rw [add_sub_add_comm]
  refine (abs_add_le ..).trans ?_
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hi ha]

theorem sum (e : d.Valid) (f : d'.Valid) (hd : d.s ≤ 1) (hf : d'.s ≤ 1) (ha : 0 ≤ A)
    (hc : ∀ R > (0:ℝ), |d.band R/d.s - d'.band R/d'.s| ≤ A*tail R) :
    |d.value/d.s - d'.value/d'.s| ≤ 2*A*(1-ratio)⁻¹ := by
  obtain ⟨N,hN,hN'⟩ := ((Data.eventual e).and (Data.eventual f)).exists
  rw [hN,hN',Finset.sum_div,Finset.sum_div,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i _ => shell e f hd hf ha hc i).trans ?_)
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hs := summable_geometric_of_lt_one ratio_pos.le ratio_lt
  exact (hs.sum_le_tsum _ (fun i _ => pow_nonneg ratio_pos.le i)).trans_eq
    (tsum_geometric_of_lt_one ratio_pos.le ratio_lt)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low
end
