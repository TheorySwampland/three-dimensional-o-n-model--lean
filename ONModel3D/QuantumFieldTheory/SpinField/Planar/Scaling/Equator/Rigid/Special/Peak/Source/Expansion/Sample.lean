module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Remainder
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Recover all scaled coefficients from finitely many values and the geometric tail. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Expansion

open Filter Real Finset
open scoped Topology

variable {h E K B t : ℝ} {n : ℕ} {f : ℝ → ℝ} {c : ℕ → ℝ}

open Matrix

theorem samples (hn : 2 ≤ n) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {h B : ℝ} {c : ℕ → ℝ}, 0 < h → 0 ≤ B →
      (∀ t : ℝ, |t| ≤ h → |∑ i ∈ range n, c i * t^i| ≤ B) →
      ∀ i < n, |c i * h^i| ≤ A*B := by
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let v := fun i : Fin n => (i.val : ℝ) / n
  have hv : Function.Injective v := by
    intro i j h
    apply Fin.ext
    exact_mod_cast (div_left_inj₀ hn'.ne').mp h
  let M := vandermonde v
  have hm : IsUnit M.det := isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr hv)
  let D := fun i => ∑ j, |M⁻¹ i j|
  have hD (i) : 0 ≤ D i := sum_nonneg fun j _ => abs_nonneg _
  refine ⟨1 + ∑ i, D i, le_add_of_nonneg_right (sum_nonneg fun i _ => hD i),?_⟩
  intro h B c hh hB hs i hi
  let a := fun j : Fin n => c j.val * h^j.val
  have he (j : Fin n) : |(M *ᵥ a) j| ≤ B := by
    have hj : (j.val : ℝ) ≤ n := by exact_mod_cast j.isLt.le
    have h₁ : |h * v j| ≤ h := by
      rw [abs_of_nonneg (show 0 ≤ h * v j by unfold v; positivity)]
      exact mul_le_of_le_one_right hh.le ((div_le_one hn').mpr hj)
    convert! hs (h * v j) h₁ using 2
    rw [← Fin.sum_univ_eq_sum_range,mulVec,dotProduct]
    apply sum_congr rfl
    intro k _
    rw [show M j k = v j ^ k.val from vandermonde_apply _ _ _,mul_pow]
    unfold a
    ring
  let k : Fin n := ⟨i,hi⟩
  have hw : M⁻¹ *ᵥ (M *ᵥ a) = a := by
    rw [mulVec_mulVec,nonsing_inv_mul M hm,one_mulVec]
  change |a k| ≤ _
  rw [← hw,mulVec,dotProduct]
  calc
    _ ≤ ∑ j, |M⁻¹ k j| * B := (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (he j) (abs_nonneg _))
    _ = D k * B := (sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right ((single_le_sum (f := D) (fun j _ => hD j)
      (mem_univ k)).trans (le_add_of_nonneg_left zero_le_one)) hB

theorem coefficients (hn : 2 ≤ n) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {h E K : ℝ} {c : ℕ → ℝ} {f : ℝ → ℝ},
      0 < h → h ≤ 1/2 → 0 ≤ K → 0 ≤ E → (∀ i, |c i| ≤ K) →
      (∀ t : ℝ, |t| < 1 → HasSum (fun n => c n * t^n) (f t)) →
      (∀ t : ℝ, |t| ≤ 1/2 → |f t| ≤ E) → ∀ i, |c i * h^i| ≤ A*(E+K*h^n) := by
  obtain ⟨A,hA,hs⟩ := samples hn
  refine ⟨2*A,by linarith only [hA],?_⟩
  intro h E K c f hh hl hK hE hc ht he i
  have ha : 0 < A := zero_lt_one.trans_le hA
  by_cases hi : i < n
  · rw [mul_comm 2,mul_assoc]
    refine hs hh (by positivity) ?_ i hi
    intro t hx
    have hu := hx.trans hl
    have hd := remainder (f := f) one_pos hK (by simpa using hc : ∀ j, |c j * (1:ℝ)^j| ≤ K)
      (ht t (by linarith only [hu])) hu n
    rw [div_one,abs_sub_comm] at hd
    have hm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx n)
      (by positivity : 0 ≤ 2*K)
    have hj := abs_add_le ((∑ i ∈ range n, c i * t^i) - f t) (f t)
    rw [sub_add_cancel] at hj
    linarith only [hd,hm,he t hu,hE,hj]
  rw [abs_mul,abs_of_pos (by positivity : 0 < h^i)]
  calc
    _ ≤ K*h^n := mul_le_mul (hc i)
      (pow_le_pow_of_le_one hh.le (by linarith only [hl]) (not_lt.mp hi)) (by positivity) hK
    _ ≤ E+K*h^n := le_add_of_nonneg_left hE
    _ ≤ _ := le_mul_of_one_le_left (by positivity) (by linarith only [hA])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Expansion
end
