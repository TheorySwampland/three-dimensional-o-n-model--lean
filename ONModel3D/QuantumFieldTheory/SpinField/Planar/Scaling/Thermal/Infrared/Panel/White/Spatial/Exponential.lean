module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Spatial.Doubling
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Spatial.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Spatial.Squeeze

/-!
# Exponential moments uniform in temperature and profile

Choose the grid dilation from the scale inequality, then the
exponential parameter from the finite comparison cost. Both choices
precede the inner radius and the family of local readings.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Spatial

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open Equator.Window.Ramp.Budget.Trial.Spatial (Reading Scale normalized integrable budget budget_pos reduce)
open scoped Topology

variable {b : Length.Band} {r m n p : ℕ} {o x y : Site} {s : ℕ → ℝ} {β C : ℝ}
variable {F : Reading} {k : ℕ} {t L : ℝ}

theorem parameter (h : 1 ≤ C) (hk : 3 ≤ k) (L : ℝ) :
    ∃ t : ℝ, 0 < t ∧ budget L k * t * C ≤ 1 ∧
      t * (2 * C * (2*(k:ℝ))^β) ≤ Real.log 2 := by
  have hC : 0 < C := zero_lt_one.trans_le h
  have hb := budget_pos L k
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  let D := 2 * C * (2*(k:ℝ))^β
  have hD : 0 < D := by unfold D; positivity
  let t := min (1 / (budget L k * C)) (Real.log 2 / D)
  refine ⟨t,by unfold t; positivity,?_,(le_div_iff₀ hD).mp (min_le_right _ _)⟩
  rw [mul_comm _ t,mul_assoc]
  exact (le_div_iff₀ (mul_pos hb hC)).mp (min_le_left _ _)

theorem Control.initial (h : Control b s C r F) (hs : Scale s β C)
    (hr : 1 ≤ r) (hn : 2*r ≤ n) (hk : n < 2*k*r) (ht : 0 < t)
    (ht' : t * (2 * C * (2*(k:ℝ))^β) ≤ Real.log 2) :
    Bound b s r F n t := by
  intro o
  have hc : Continuous (fun σ => Real.exp (t * normalized s r F n o σ)) :=
    (continuous_const.mul (h.continuous_normalized hn o)).rexp
  refine (integral_mono (integrable (reference b n o) hc) (integrable_const (2:ℝ)) ?_).trans_eq
    (by simp)
  intro σ
  exact (Real.exp_le_exp.mpr
    ((mul_le_mul_of_nonneg_left (h.small hs hr hn hk o σ) ht.le).trans ht')).trans_eq
      (Real.exp_log zero_lt_two)

theorem exponential (ht : Current.BoundedTwist) (hC : 1 ≤ C) (hβ : β < 3) :
    ∃ t : ℝ, 0 < t ∧ ∀ (b : Length.Band) (s : ℕ → ℝ), Scale s β C →
      ∀ {r : ℕ} {F : Reading}, 1 ≤ r → Control b s C r F →
      ∀ {n : ℕ}, 2*r ≤ n → Bound b s r F n t := by
  obtain ⟨L,hL,hd⟩ := cost_exists ht
  obtain ⟨k,hk,hg⟩ := gain hC hβ
  have hk' : 0 < k := by omega
  obtain ⟨t,ht,hu,hv⟩ := parameter hC hk L
  refine ⟨t,ht,?_⟩
  intro b s hs r F hr h n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases hi : n < 2*k*r
    · exact h.initial hs hr hn hi ht hv
    let m := n/k
    have hm : 2*r ≤ m := (Nat.le_div_iff_mul_le hk').mpr
      ((show 2*r*k = 2*k*r by ring).le.trans (le_of_not_gt hi))
    have hl : k*m ≤ n := Nat.mul_div_le n k
    have hh : 3*m ≤ n := (Nat.mul_le_mul_right _ hk).trans hl
    have hw : n < (m+1)*k := (Nat.div_lt_iff_lt_mul hk').mp (Nat.lt_succ_self _)
    have hb := ih m (by omega) hm
    intro o
    exact reduce (h.continuous_normalized hn o) (h.nonneg_normalized hs hr hn o)
      (budget_pos L k) ht hu (h.mean hs hr hn o)
      (h.doubled hs hr hm hh hw (hg hs hr (by omega) hl) hL (hd b) ht hb o)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Spatial
end
