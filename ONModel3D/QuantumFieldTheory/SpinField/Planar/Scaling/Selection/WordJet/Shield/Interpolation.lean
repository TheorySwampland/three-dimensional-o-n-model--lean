module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield.Approximation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A coarse moment of the four original densities and a small first
moment of the separation error imply every required fixed moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield

open Finset PowerSeries Refine

variable {Ω : Type} {s : Finset Ω} {q : Ω → ℝ} {k m p i : ℕ} {M : ℝ}
    {z : Ω → Thread.Chain Direction}

def size (s : Finset Ω) (q : Ω → ℝ) (k m : ℕ) (f : Ω → Direction) : ℝ :=
  ∑ x ∈ s, q x * testNorm k 1 (f x)^m

structure Initial (s : Finset Ω) (q : Ω → ℝ) (z : Ω → Thread.Chain Direction)
    (i k m : ℕ) (M : ℝ) : Prop where
  all : size s q k m (fun x => (z x).full (i+1)) ≤ M
  base : size s q k m (fun x => (z x).near i) ≤ M
  earlier : size s q k m (fun x => (z x).full i) ≤ M
  inside : size s q k m (fun x => (z x).added i) ≤ M

theorem mixed_size (hq : ∀ x ∈ s, 0 ≤ q x) (hM : 0 ≤ M)
    {f g : Ω → Direction}
    (hf : size s q k (m*2) f ≤ M) (hg : size s q k (m*2) g ≤ M) :
    ∑ x ∈ s, q x * (testNorm k 1 (f x)*testNorm k 1 (g x))^m ≤ M := by
  simp only [mul_pow]
  apply le_of_sq_le_sq _ hM
  have ht := weighted_square hq (fun x => testNorm k 1 (f x)^m) (fun x => testNorm k 1 (g x)^m)
  simp only [← pow_mul] at ht
  rw [sq M]
  exact ht.trans (mul_le_mul hf hg
    (sum_nonneg fun x hx => mul_nonneg (hq x hx) (pow_nonneg (apply_nonneg _ _) _)) hM)

theorem Initial.coarse (h : Initial s q z i k ((p+1)*2) M)
    (hq : ∀ x ∈ s, 0 ≤ q x) (hM : 0 ≤ M) :
    ∑ x ∈ s, q x * |coeff k ((z x).defect i)|^(p+1) ≤ 2^(p+1) * M := by
  have h₁ := mixed_size hq hM h.all h.base
  have h₂ := mixed_size hq hM h.earlier h.inside
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (add_le_add h₁ h₂)
    (by positivity : 0 ≤ (2:ℝ)^p)).trans_eq (by ring))
  simp only [← sum_add_distrib, mul_sum]
  refine sum_le_sum fun x hx => ?_
  rw [← mul_add, mul_left_comm ((2:ℝ)^p)]
  refine mul_le_mul_of_nonneg_left ?_ (hq x hx)
  have hc : |coeff k ((z x).defect i)| ≤ testNorm k 1 ((z x).defect i) := by
    simpa only [realNorm_eq, abs_one, one_pow, mul_one] using
      coeff_le_radius realNorm k 1 (le_refl k) ((z x).defect i)
  unfold Thread.Chain.defect at hc
  have he := hc.trans ((map_sub_le_add _ _ _).trans
    (add_le_add (map_mul_le_mul _ _ _) (map_mul_le_mul _ _ _)))
  exact (pow_le_pow_left₀ (abs_nonneg _) he _).trans (add_pow_le
    (mul_nonneg (apply_nonneg _ _) (apply_nonneg _ _))
    (mul_nonneg (apply_nonneg _ _) (apply_nonneg _ _)) (p+1))

theorem interpolate (hq : ∀ x ∈ s, 0 ≤ q x) (f : Ω → ℝ) (p : ℕ) :
    (∑ x ∈ s, q x * |f x|^(p+1))^2 ≤
      (∑ x ∈ s, q x * |f x|) * (∑ x ∈ s, q x * |f x|^(2*p+1)) :=
  sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun x hx => mul_nonneg (hq x hx) (abs_nonneg _))
    (fun x hx => mul_nonneg (hq x hx) (by positivity))
    (fun _ _ => le_of_eq (by ring))

theorem Initial.precise {a : ℝ} {d A : ℕ}
    (h : Initial s q z i k ((2*p+1)*2) (a^d)⁻¹)
    (hq : ∀ x ∈ s, 0 ≤ q x) (ha : 0 < a) (ht : (2:ℝ)^(2*p+1)*a ≤ 1)
    (he : ∑ x ∈ s, q x * |coeff k ((z x).defect i)| ≤ a^(d+1+2*A)) :
    ∑ x ∈ s, q x * |coeff k ((z x).defect i)|^(p+1) ≤ a^A := by
  apply le_of_sq_le_sq _ (by positivity)
  refine (interpolate hq (fun x => coeff k ((z x).defect i)) p).trans
    ((mul_le_mul he (h.coarse hq (by positivity))
      (sum_nonneg fun x hx => mul_nonneg (hq x hx) (by positivity)) (by positivity)).trans ?_)
  calc
    _ = ((2:ℝ)^(2*p+1)*a) * (a^A)^2 * (a^d*(a^d)⁻¹) := by
      rw [pow_add, pow_succ, mul_comm 2 A, pow_mul]; ring
    _ ≤ _ := by
      rw [mul_inv_cancel₀ (pow_pos ha d).ne', mul_one]
      exact mul_le_of_le_one_left (sq_nonneg _) ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield
