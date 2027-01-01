module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Variation.Sample
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Extract a first derivative from the normalized jet, undoing the common
partition function of the two marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation

open Real Filter Source.Expansion
open scoped Topology

variable {C K D X A d r : ℝ} {n : ℕ} {f g h : ℝ → ℝ}

def joint (f g : ℝ → ℝ) (t : ℝ) := f (t/8) * g (t/8)^2

theorem joint_derivative (hf : HasDerivAt f d 0) (hg : HasDerivAt g r 0) :
    HasDerivAt (joint f g) ((d*g 0^2+f 0*(2*g 0*r))/8) 0 := by
  have he := (hasDerivAt_id' (0:ℝ)).div_const 8
  have hv : HasDerivAt (fun t : ℝ => f t * g t^2) (d*g 0^2+f 0*(2*g 0*r)) (0/8) := by
    rw [zero_div]
    simpa using! hf.mul (hg.pow 2)
  refine (hv.comp 0 he).congr_deriv ?_
  ring

theorem joint_bound (hc : 1 ≤ C) (hf : HasDerivAt f d 0) (hg : Series 2 g)
    (h₀ : g 0 = C⁻¹) (he : |f 0| ≤ K) (hd : |deriv (joint f g) 0| ≤ A) :
    |d| ≤ 8*C^2*A + 4*C*K := by
  have hp := zero_lt_one.trans_le hc
  obtain ⟨c,hc',hs⟩ := hg
  have hr := Source.Expansion.derivative (by norm_num : (0:ℝ) ≤ 2) hc' hs
  let v := deriv (joint f g) 0
  have h : d = 8*C^2*v - 2*C*f 0*c 1 := by
    unfold v
    rw [(joint_derivative hf hr).deriv,h₀]
    field_simp
    ring
  rw [h]
  refine (abs_sub ..).trans ?_
  rw [abs_mul,abs_of_pos (by positivity : 0 < 8*C^2),abs_mul,abs_mul,
    abs_of_pos (by positivity : 0 < 2*C)]
  refine add_le_add (mul_le_mul_of_nonneg_left hd (by positivity)) ?_
  exact (mul_le_mul (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2*C)) (hc' 1)
    (abs_nonneg _) (mul_nonneg (by positivity) ((abs_nonneg _).trans he))).trans_eq (by ring)

def Recovery (n : ℕ) (C K A : ℝ) : Prop :=
  ∀ {D X d : ℝ} {f g : ℝ → ℝ}, 2 ≤ D → 0 ≤ X → X^103 * D^100 ≤ D^(n+1) →
    HasDerivAt f d 0 → Series 2 g → g 0 = C⁻¹ →
    (∀ t, |t| ≤ 1 → |f t| ≤ K / D^100) →
    (∀ t, |t| ≤ 1 → |g t| ≤ 1) →
    Jet (n+1) (X^103) (joint f g) → |d * D^10| ≤ A / D

theorem recovery (hn : 1 ≤ n) (hc : 1 ≤ C) (hk : 1 ≤ K) :
    ∃ A ≥ (1:ℝ), Recovery n C K A := by
  obtain ⟨H,hH,hs⟩ := Jet.sample (n := n+1) (by omega)
  have hp := zero_lt_one.trans_le hc
  have hq := zero_lt_one.trans_le hk
  have hh := zero_lt_one.trans_le hH
  let A := 8*C^2*(H*(K+1)) + 4*C*K
  have ha : 0 ≤ A := by unfold A; positivity
  refine ⟨1+A,le_add_of_nonneg_right ha,?_⟩
  intro D X d f g hD hX hx hf hg h₀ he hu hj
  have hd : 0 < D := by linarith only [hD]
  have hb : D⁻¹ ≤ 1/2 := by rw [inv_eq_one_div]; gcongr
  have hi := hs (inv_pos.mpr hd) hb (by positivity : 0 ≤ K/D^100) hj
    (fun t ht => by
      have ht' : |t/8| ≤ 1 := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<8)]; linarith
      rw [joint,abs_mul,abs_pow]
      exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) (hu _ ht'))).trans
        (he _ ht'))
  have hl : X^103*(D⁻¹)^(n+1) ≤ 1/D^100 := by
    rw [inv_pow,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact hx
  have hw : |deriv (joint f g) 0| ≤ H*(K+1)/D^98 := by
    refine hi.2.1.trans ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hl) hh.le) (sq_nonneg _)).trans_eq ?_)
    field_simp
  have hm := joint_bound hc hf hg h₀ (he 0 (by norm_num)) hw
  have hn : (1:ℝ) ≤ D := by linarith only [hD]
  have hr : K / D^100 ≤ K / D^98 := by gcongr; norm_num
  have hv : |d| ≤ A / D^98 := by
    refine hm.trans ((add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 4*C))).trans_eq ?_)
    unfold A
    ring
  rw [abs_mul,abs_of_pos (by positivity : 0 < D^10)]
  refine (mul_le_mul_of_nonneg_right hv (by positivity)).trans ?_
  rw [div_mul_eq_mul_div]
  refine le_trans (b := A / D^11 * D^10) ?_ ?_
  · rw [div_mul_eq_mul_div]
    gcongr; norm_num
  rw [show A / D^11 * D^10 = A/D by field_simp]
  gcongr
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation
end
