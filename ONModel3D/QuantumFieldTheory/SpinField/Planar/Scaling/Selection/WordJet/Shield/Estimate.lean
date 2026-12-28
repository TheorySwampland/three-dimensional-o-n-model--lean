module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield.Truncate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Transferring a real mixing estimate to the multiplicative density
error of a weight which splits at a gap. Only its own fourth moment is
needed. Neither projected density is estimated on a foreign law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield

open Finset PowerSeries Refine

variable {Ω B U V : Type} {s : Finset Ω} {q : Ω → ℝ}
    {b : Ω → B} {u : Ω → U} {v : Ω → V} {σ : Ω → Ω → Ω}
    {k : ℕ} {δ K T : ℝ} {f : Ω → Direction}

theorem test_square (k : ℕ) {a : ℝ} (ha : |a| ≤ 1) (F G P R : Direction) :
    (coeff k (C a * (F*G - P*R)))^2 ≤
      testNorm k 1 F ^ 4 + testNorm k 1 G ^ 4 + testNorm k 1 P ^ 4 + testNorm k 1 R ^ 4 := by
  have hc : |coeff k (C a * (F*G - P*R))| ≤ testNorm k 1 (F*G - P*R) := by
    have h₁ : |coeff k (C a * (F*G - P*R))| ≤ testNorm k 1 (C a * (F*G - P*R)) := by
      simpa only [realNorm_eq, abs_one, one_pow, mul_one] using
        coeff_le_radius realNorm k 1 (le_refl k) (C a * (F*G - P*R))
    rw [test_scale] at h₁
    exact h₁.trans (mul_le_of_le_one_left (apply_nonneg _ _) ha)
  have hb := hc.trans ((map_sub_le_add _ _ _).trans
    (add_le_add (map_mul_le_mul _ _ _) (map_mul_le_mul _ _ _)))
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) hb 2).trans ?_
  generalize testNorm k 1 F = x
  generalize testNorm k 1 G = y
  generalize testNorm k 1 P = z
  generalize testNorm k 1 R = w
  linarith only [sq_nonneg (x*y-z*w), sq_nonneg (x^2-y^2), sq_nonneg (z^2-w^2)]

/-- A cut exchanges the inside while preserving the base and outside.
The product identity follows from a factorization of the weight at
this particular cut. -/
structure Cut (s : Finset Ω) (b : Ω → B) (u : Ω → U) (v : Ω → V)
    (σ : Ω → Ω → Ω) (f : Ω → Direction) : Prop where
  base : ∀ x ∈ s, ∀ y ∈ s, b x = b y → b (σ x y) = b x
  inside : ∀ x ∈ s, ∀ y ∈ s, b x = b y → u (σ x y) = u y
  outside : ∀ x ∈ s, ∀ y ∈ s, b x = b y → v (σ x y) = v x
  product : ∀ x ∈ s, ∀ y ∈ s, b x = b y → f (σ x y) * f (σ y x) = f x * f y

theorem Cut.test (h : Cut s b u v σ f) (q : Ω → ℝ) (φ : B → U → V → ℝ)
    {x y : Ω} (hx : x ∈ s) (hy : y ∈ s) (he : b x = b y) :
    test b u v s q f φ (σ x y) (σ y x) = crossed b u v s q f φ x y := by
  have h₀ := h.base x hx y hy he
  have h₁ := h.inside x hx y hy he
  have h₂ := h.outside x hx y hy he
  have hv := project_const (b := fun z => (b z,v z)) (x := σ x y) (y := x)
    (Prod.ext h₀ h₂) s q f
  have hu := project_const (b := fun z => (b z,u z)) (x := σ x y) (y := y)
    (Prod.ext (h₀.trans he) h₁) s q f
  rw [Shield.test, crossed, h₀, h₁, h₂, h.product x hx y hy he, hv, hu]

theorem estimate (hq : ∀ x ∈ s, 0 ≤ q x) (ht : 0 < T)
    (hc : Cut s b u v σ f) (hm : mix s q b σ δ)
    (hf : ∑ x ∈ s, q x * testNorm k 1 (f x)^4 ≤ K) :
    ∑ x ∈ s, q x * |coeff k (defect b u v s q f x)| ≤ T * δ + 8 * K / T := by
  obtain ⟨φ, hφ, htest⟩ := test_coefficient b u v hq f k
  let F := test b u v s q f φ
  let G := crossed b u v s q f φ
  let P := project s q (fun z => (b z,v z)) f
  let Q := project s q (fun z => (b z,u z)) f
  let N (x : Direction) := testNorm k 1 x ^ 4
  have hp : ∑ x ∈ s, q x * N (P x) ≤ K := (project_fourth hq k _ _).trans hf
  have hr : ∑ x ∈ s, q x * N (Q x) ≤ K := (project_fourth hq k _ _).trans hf
  have hu : total s q b (fun x y => N (f x) + N (f y) + N (P x)) ≤ 3*K := by
    rw [total_add, total_add, total, total, total, twin_left hq, twin_right hq, twin_left hq]
    exact (add_le_add (add_le_add hf hf) hp).trans_eq (by ring)
  have hF : total s q b (fun x y => coeff k (F x y)^2) ≤ 4*K := by
    refine (total_mono hq (G := fun x y => N (f x)+N (f y)+N (P x)+N (Q x))
      (fun x y => test_square k (hφ _ _ _) _ _ _ _)).trans ?_
    have ht₁ : total s q b (fun x _ => N (Q x)) = ∑ x ∈ s, q x * N (Q x) := twin_left hq b _
    rw [total_add, ht₁]
    exact (add_le_add hu hr).trans_eq (by ring)
  have hG : total s q b (fun x y => coeff k (G x y)^2) ≤ 4*K := by
    refine (total_mono hq (G := fun x y => N (f x)+N (f y)+N (P x)+N (Q y))
      (fun x y => test_square k (hφ _ _ _) _ _ _ _)).trans ?_
    have ht₂ : total s q b (fun _ y => N (Q y)) = ∑ x ∈ s, q x * N (Q x) := twin_right hq b _
    rw [total_add, ht₂]
    exact (add_le_add hu hr).trans_eq (by ring)
  have h := truncate hq ht hm
    (fun _ hx _ hy h => congrArg (coeff k) (hc.test q φ hx hy h)) hF hG
  have hz : total s q b (fun x y => coeff k (G x y)) = 0 := by
    rw [← joint_coeff, show joint s q b G = 0 from centered b u v hq f φ, map_zero]
  rw [hz, sub_zero] at h
  rw [htest, joint_coeff]
  exact (le_abs_self _).trans (h.trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield
