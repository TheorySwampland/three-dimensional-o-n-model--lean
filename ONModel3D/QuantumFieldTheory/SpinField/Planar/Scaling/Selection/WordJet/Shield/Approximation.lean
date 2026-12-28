module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Thread.Chain
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A common weight may approximate all four formal densities in
second moment. This error is paid after taking the two products and
before extending the sparse path. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield

open Finset PowerSeries Refine

variable {Ω B U V A I : Type} {s : Finset Ω} {q : Ω → ℝ}
    {b : Ω → B} {u : Ω → U} {v : Ω → V}
    {S : Finset I} {T : Finset A} {P : A → Ω → Direction} {tag : A → Option I}
    {k i : ℕ} {K H δ η : ℝ} {W : Ω → Direction}
    {z : Ω → Thread.Chain Direction}

def Near (s : Finset Ω) (q : Ω → ℝ) (k : ℕ) (a f : Ω → Direction) (η : ℝ) : Prop :=
  ∑ x ∈ s, q x * testNorm k 1 (a x - f x)^2 ≤ η^2

theorem product_error (hq : ∀ x ∈ s, 0 ≤ q x) (hη : 0 ≤ η) (hK : 0 ≤ K)
    {a d f g : Ω → Direction}
    (ha : Near s q k a f η) (hd : Near s q k d g η)
    (hf : ∑ x ∈ s, q x * testNorm k 1 (f x)^2 ≤ K^2)
    (hg : ∑ x ∈ s, q x * testNorm k 1 (g x)^2 ≤ K^2) :
    ∑ x ∈ s, q x * testNorm k 1 (a x * d x - f x * g x) ≤ η^2 + 2*η*K := by
  let N := testNorm k 1
  have h₁ := cauchy (X := fun x => N (a x-f x)) (Y := fun x => N (d x-g x)) hη hη hq ha hd
  have h₂ := cauchy (X := fun x => N (a x-f x)) (Y := fun x => N (g x)) hη hK hq ha hg
  have h₃ := cauchy (X := fun x => N (f x)) (Y := fun x => N (d x-g x)) hK hη hq hf hd
  refine le_trans ?_ ((add_le_add (add_le_add h₁ h₂) h₃).trans_eq (by ring))
  simp only [← sum_add_distrib, ← mul_add]
  refine sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ?_ (hq x hx)
  rw [mul_add (N (a x-f x)), show a x*d x-f x*g x =
    (a x-f x)*(d x-g x) + (a x-f x)*g x + f x*(d x-g x) by ring]
  exact (map_add_le_add _ _ _).trans (add_le_add
    ((map_add_le_add _ _ _).trans (add_le_add (map_mul_le_mul _ _ _) (map_mul_le_mul _ _ _)))
    (map_mul_le_mul _ _ _))

/-- On the fine experiment, all four rows come from one and the same
potential. The index i refers to a single extension of the path. -/
structure Box (s : Finset Ω) (q : Ω → ℝ) (b : Ω → B) (u : Ω → U) (v : Ω → V)
    (W : Ω → Direction) (z : Ω → Thread.Chain Direction) (i k : ℕ) (η : ℝ) : Prop where
  all : Near s q k (fun x => (z x).full (i+1)) (project s q (fun x => (b x,u x,v x)) W) η
  base : Near s q k (fun x => (z x).near i) (project s q b W) η
  earlier : Near s q k (fun x => (z x).full i) (project s q (fun x => (b x,v x)) W) η
  inside : Near s q k (fun x => (z x).added i) (project s q (fun x => (b x,u x)) W) η

theorem project_second (hq : ∀ x ∈ s, 0 ≤ q x) (hm : ∑ x ∈ s, q x ≤ 1)
    (hK : 1 ≤ K) (hw : ∑ x ∈ s, q x * testNorm k 1 (W x)^4 ≤ K) (b : Ω → B) :
    ∑ x ∈ s, q x * testNorm k 1 (project s q b W x)^2 ≤ K^2 := by
  have hp := (project_fourth hq k b W).trans hw
  have he := square hq hm (fun x => testNorm k 1 (project s q b W x)^2)
  simp only [← pow_mul, show (2:ℕ)*2=4 by decide] at he
  exact (le_of_sq_le_sq ((he.trans hp).trans (le_self_pow₀ hK (by decide : (2:ℕ) ≠ 0)))
    (zero_le_one.trans hK)).trans (le_self_pow₀ hK (by decide : (2:ℕ) ≠ 0))

theorem Box.transfer (h : Box s q b u v W z i k η)
    (hq : ∀ x ∈ s, 0 ≤ q x) (hm : ∑ x ∈ s, q x ≤ 1)
    (hK : 1 ≤ K) (hw : ∑ x ∈ s, q x * testNorm k 1 (W x)^4 ≤ K) (hη : 0 ≤ η) :
    ∑ x ∈ s, q x * |coeff k ((z x).defect i)| ≤
      (∑ x ∈ s, q x * |coeff k (defect b u v s q W x)|) + 2*(η^2 + 2*η*K) := by
  have h₁ := product_error hq hη (zero_le_one.trans hK) h.all h.base
    (project_second hq hm hK hw _) (project_second hq hm hK hw _)
  have h₂ := product_error hq hη (zero_le_one.trans hK) h.earlier h.inside
    (project_second hq hm hK hw _) (project_second hq hm hK hw _)
  rw [two_mul (η^2 + 2*η*K)]
  refine le_trans ?_ (add_le_add le_rfl (add_le_add h₁ h₂))
  simp only [← sum_add_distrib, ← mul_add]
  refine sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ?_ (hq x hx)
  have hb (D : Direction) : |coeff k D| ≤ testNorm k 1 D := by
    simpa only [realNorm_eq, abs_one, one_pow, mul_one] using coeff_le_radius realNorm k 1 le_rfl D
  let p := project s q (fun x => (b x,u x,v x)) W x * project s q b W x
  let r := project s q (fun x => (b x,v x)) W x * project s q (fun x => (b x,u x)) W x
  rw [show (z x).defect i = defect b u v s q W x +
    (((z x).full (i+1) * (z x).near i - p) - ((z x).full i * (z x).added i - r)) by
      unfold Thread.Chain.defect defect p r; ring, map_add, map_sub]
  exact (abs_add_le _ _).trans (add_le_add le_rfl
    ((abs_sub _ _).trans (add_le_add (hb _) (hb _))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield
