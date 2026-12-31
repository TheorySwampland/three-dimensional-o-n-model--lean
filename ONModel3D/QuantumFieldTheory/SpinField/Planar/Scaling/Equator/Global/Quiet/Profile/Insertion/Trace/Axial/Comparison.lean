module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Trace.Axial.Cell
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Compare the finite logarithmic jump quadrature to the
central derivative divided by the true two-point correlation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame.Axial

open NonGaussian Real MeasureTheory Set
open Threshold (axial)
open Window.Ramp.Budget.Plan.Scale (State)

variable {ν : State} {n m N : ℕ} {t v D H : ℝ} {j : ℝ → ℝ}

def oneSide (ν : State) (n m : ℕ) :=
  (m:ℝ) * ((axial ν n - axial ν (n+1))/axial ν m)

def slope (ν : State) (m : ℕ) :=
  (m:ℝ) / 2 * (axial ν (m+1) - axial ν (m-1)) / axial ν m

def quadrature (ν : State) (j : ℝ → ℝ) (t : ℝ) (N : ℕ) (v : ℝ) :=
  - (∑ n ∈ Finset.Ico 2 N, (mass ν j t n n v + mass ν j t n (n+1) v)) / 2

theorem price.mass_le (p : price ν D) (hν : IsFreeBoundaryState betaChi ν)
    (hD : 0 < D) (hH : 0 ≤ H) (hb : ∀ x, |j x| ≤ H)
    (hl : ∀ x y, |j x-j y| ≤ H * |x-y|)
    (hn : 2 ≤ n) (he : m = n ∨ m = n+1) (hv : v ∈ cell t m) :
    |mass ν j t n m v - j v * oneSide ν n m| ≤ 2*H*(D+D^2)/n := by
  have hm : 2 ≤ m := by omega
  have hp := length_pos hm t
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hm' : (m:ℝ) ≤ 2*n := by exact_mod_cast (by omega : m ≤ 2*n)
  obtain ⟨ha,hd,hr⟩ := p.bounds hν hn he
  let y := drop ν n
  have ha₁ : |mass ν j t n m v - j v * y / length t m| ≤ H*(D/n) := by
    rw [mass,indicator_of_mem hv,← sub_div,← sub_mul,abs_div,abs_mul,abs_of_pos hp,
      abs_of_nonneg ha,div_le_iff₀ hp]
    exact (mul_le_mul ((hl _ _).trans
      (mul_le_mul_of_nonneg_left (distance hv he) hH)) hd ha (by positivity)).trans_eq (by ring)
  have ha₂ : |j v * y / length t m - j v * y * m| ≤ H*(D/n) := by
    rw [div_eq_mul_inv,← mul_sub,abs_mul,abs_mul,abs_of_nonneg ha]
    exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) ha)
      (density_error hm t)).trans (mul_le_mul (hb _) hd ha hH)
  have ha₃ : |j v * y * m - j v * oneSide ν n m| ≤ H * (2*n) * (D/n)^2 := by
    rw [oneSide,mul_right_comm (j v) y,← mul_assoc (j v),← mul_sub,abs_mul,abs_mul (j v) (m:ℝ),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m),abs_sub_comm]
    exact mul_le_mul (mul_le_mul (hb _) hm' (Nat.cast_nonneg _) hH) hr
      (abs_nonneg _) (by positivity)
  refine (abs_sub_le _ (j v * y / length t m) _).trans
    ((add_le_add ha₁ ((abs_sub_le _ (j v * y * m) _).trans (add_le_add ha₂ ha₃))).trans_eq ?_)
  field_simp
  ring

theorem quadrature_eq (hm : 3 ≤ m) (hN : m < N) (hv : width (t-v) = m) :
    quadrature ν j t N v = -(mass ν j t m m v + mass ν j t (m-1) m v)/2 := by
  rw [quadrature,Finset.sum_add_distrib,Finset.sum_eq_single_of_mem m
    (Finset.mem_Ico.mpr ⟨by omega,hN⟩)]
  · rw [Finset.sum_eq_single_of_mem (m-1) (Finset.mem_Ico.mpr ⟨by omega,by omega⟩),
      Nat.sub_add_cancel (by omega : 1 ≤ m)]
    intro i hi hne
    have := (Finset.mem_Ico.mp hi).1
    exact indicator_of_notMem (fun h => hne (by
      have := (mem_cell (by omega : 2 ≤ i+1)).mp h
      omega)) _
  intro i hi hne
  exact indicator_of_notMem (fun h => hne (((mem_cell (Finset.mem_Ico.mp hi).1).mp h).symm.trans hv)) _

theorem slope_eq (ν : State) (hm : 1 ≤ m) :
    slope ν m = -(oneSide ν m m + oneSide ν (m-1) m)/2 := by
  rw [slope,oneSide,oneSide,Nat.sub_add_cancel hm]
  ring

theorem price.quadrature_le (p : price ν D) (hν : IsFreeBoundaryState betaChi ν)
    (hD : 0 < D) (hH : 0 ≤ H) (hb : ∀ x, |j x| ≤ H)
    (hl : ∀ x y, |j x-j y| ≤ H * |x-y|)
    (hm : 3 ≤ width (t-v)) (hN : width (t-v) < N) (hv : |v| ≤ 2) :
    |quadrature ν j t N v - j v * slope ν (width (t-v))| ≤
      4*H*(D+D^2)*exp (2-t) := by
  let m := width (t-v)
  have h₀ : v ∈ cell t m := (mem_cell (by omega : 2 ≤ m)).mpr rfl
  have h₁ (n : ℕ) (hn : 2 ≤ n) (he : m = n ∨ m = n+1) :
      |mass ν j t n m v - j v * oneSide ν n m| ≤ 4*H*(D+D^2)*exp (2-t) := by
    have hx : exp (t-2) ≤ 2*n := by
      have hp : (m:ℝ) ≤ 2*n := by exact_mod_cast (by omega : m ≤ 2*n)
      exact (exp_le_exp.mpr (by linarith only [(abs_le.mp hv).2] : t-2 ≤ t-v)).trans
        ((Nat.le_ceil _).trans hp)
    refine (p.mass_le hν hD hH hb hl hn he h₀).trans ?_
    rw [show 2-t = -(t-2) by ring,exp_neg,← div_eq_mul_inv,
      div_le_div_iff₀ (Nat.cast_pos.mpr (by omega : 0 < n)) (exp_pos _)]
    exact (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 2*H*(D+D^2))).trans_eq (by ring)
  have ha := h₁ m (by omega) (.inl rfl)
  have hb' := h₁ (m-1) (by omega) (.inr (by omega))
  rw [quadrature_eq hm hN rfl,slope_eq ν (by omega)]
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp ha).2,(abs_le.mp hb').2],
    by linarith only [(abs_le.mp ha).1,(abs_le.mp hb').1]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame.Axial
end
