module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Low.Line
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! In rescaled curvature units the full neighborhood stays away
from each singular denominator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open Source.Motion
open Source.Gate (width_pos)
open scoped Topology

variable {s t u h R q r L ℓ C K ε a : ℝ} {x : Point 2} {m : ℕ}

open scoped ContDiff
open Source.Gate (safe safe_pos safe_eq)
namespace Model

variable {v z : Point 2} {A : ℝ}

def good (p : Parameters) :=
  p.1.1 ∈ Icc (0:ℝ) 1 ∧ p.1.2 ∈ Icc (0:ℝ) 1 ∧ |p.2.1| ≤ 1/1000 ∧
  ‖p.2.2.1‖ ≤ 2 ∧ ‖p.2.2.2‖ ≤ 4

theorem safe_range (ha : |a| ≤ 1/1000) (hx : ‖x‖ ≤ 10) :
    safe (D a x) ∈ Icc (9/10:ℝ) (11/10) := by
  have hq := (quadratic_norm x).trans (pow_le_pow_left₀ (norm_nonneg _) hx 2)
  have hb : |a*Source.quadratic x| ≤ (1/1000:ℝ)*10^2 := by
    rw [abs_mul,abs_of_nonneg (Source.quadratic_nonneg _)]
    exact mul_le_mul ha hq (Source.quadratic_nonneg _) (by norm_num)
  rw [abs_le] at hb
  have hh : D a x ∈ Icc (9/10:ℝ) (11/10) := by
    unfold Source.Motion.D Q
    constructor <;> linarith only [hb]
  rw [safe_eq (le_trans (by norm_num) hh.1)]
  exact hh

theorem gain_range {p : Parameters} (h : good p) : gain p ∈ Icc (1/2:ℝ) 2 := by
  obtain ⟨_,hu,ha,hx,_⟩ := h
  have he : |p.1.2^2*p.2.1| ≤ 1/1000 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hu.1 hu.2)).trans ha
  have h₁ := safe_range ha (hx.trans (by norm_num))
  have h₂ := safe_range he (hx.trans (by norm_num))
  rw [gain,mem_Icc,le_div_iff₀ (safe_pos _),div_le_iff₀ (safe_pos _)]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

theorem argument_bound {p : Parameters} (h : good p) : ‖argument p‖ ≤ 10 := by
  have hg := gain_range h
  obtain ⟨ht,hu,_,hx,hy⟩ := h
  have he : (exp p.1.1*gain p)⁻¹ ≤ 2 := by
    rw [← one_div,div_le_iff₀ (mul_pos (exp_pos _) (gain_pos _))]
    linarith only [le_mul_of_one_le_left (gain_pos p).le (one_le_exp ht.1),hg.1]
  unfold argument
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (inv_pos.mpr (mul_pos (exp_pos _) (gain_pos _))).le,
    Real.norm_of_nonneg hu.1]
  linarith only [mul_le_mul he hy (norm_nonneg _) zero_le_two,
    mul_le_of_le_one_left (norm_nonneg p.2.2.1) hu.2,hx]

theorem log_bound {a : ℝ} (ha : a ∈ Icc (1/2:ℝ) 2) : |log a| ≤ 1 := by
  have hp : 0 < a := by linarith only [ha.1]
  have h₁ := log_le_sub_one_of_pos hp
  have h₂ := log_le_sub_one_of_pos (inv_pos.mpr hp)
  have h₃ : a⁻¹ ≤ 2 := by
    rw [← one_div,div_le_iff₀ hp]
    linarith only [ha.1]
  rw [log_inv] at h₂
  rw [abs_le]
  constructor <;> linarith only [ha.2,h₁,h₂,h₃]

theorem value_bound {p : Parameters} (h : good p) : |value p| ≤ 3 := by
  have hu := safe_range h.2.2.1 (argument_bound h)
  have hh := log_bound (gain_range h)
  have he := log_bound (a := safe (D p.2.1 (argument p)))
    ⟨by linarith only [hu.1],by linarith only [hu.2]⟩
  unfold value
  rw [abs_le] at he hh ⊢
  constructor <;> linarith only [he,hh,h.1.1,h.1.2]

theorem norm_bound {p : Parameters} (h : good p) : ‖p‖ ≤ 4 := by
  simp only [Prod.norm_def,max_le_iff,Real.norm_eq_abs]
  exact ⟨⟨(abs_of_nonneg h.1.1).trans_le (h.1.2.trans (by norm_num)),
    (abs_of_nonneg h.2.1.1).trans_le (h.2.1.2.trans (by norm_num))⟩,
    h.2.2.1.trans (by norm_num),h.2.2.2.1.trans (by norm_num),h.2.2.2.2⟩

end Model
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low
end
