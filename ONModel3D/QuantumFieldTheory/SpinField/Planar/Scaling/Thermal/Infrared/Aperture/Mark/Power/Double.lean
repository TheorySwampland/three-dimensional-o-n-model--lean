module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Grid.Prices
import Mathlib.Tactic.Linarith

/-! Exclude both ordinary endpoints before sampling a time tuple.
If one small ball is too heavy, charge its neighboring cells instead. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Power

open Filter
open scoped Topology InnerProductSpace

open NonGaussian Encounter Relative NearLeg MeasureTheory
open scoped Classical

variable {Ω : Type} [MeasurableSpace Ω] {F : Relative.Clock Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {B : Finset Site} {o a b : Site} {l m L i j s n v k : ℕ} {f : Site → ℝ}


private theorem paid (hf : ∀ x ∈ B, 0 ≤ f x) (t : Site) (l : ℕ) (y : Site) :
    ballMass B l (away l t f) y ≤ ballMass B l f y := by
  refine Finset.sum_le_sum fun x hx => ?_
  by_cases he : (l:ℝ) ≤ dist x t
  · simp [away,he]
  simp only [away,ite_eq_right he,ite_self]
  split
  · exact hf _ hx
  · exact le_rfl

private theorem cut (t : Site) (l : ℕ) (f : Site → ℝ) (B : Finset Site) :
    (∑ x ∈ B, f x) = (∑ x ∈ B, away l t f x) + ballMass B l f t := by
  rw [ballMass,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases he : (l:ℝ) ≤ dist x t
  · simp [away,he]
  simp [away,he,not_le.mp he]

theorem exterior (hm : 0 < m) (hf : ∀ x ∈ B, 0 ≤ f x) (a b : Site)
    (h : ∀ y, 4*m*ballMass B l f y ≤ ∑ x ∈ B, f x) :
    (∑ x ∈ B, f x)^m ≤ 4^m * tuples B m l (away l a (away l b f)) := by
  let g := away l a (away l b f)
  have hc (t : Site) : 4*ballMass B l f t ≤ ∑ x ∈ B, f x := by
    have h₁ : (1:ℝ) ≤ m := by exact_mod_cast hm
    have h₂ : 0 ≤ ballMass B l f t := by
      refine Finset.sum_nonneg fun x hx => ?_
      split
      · exact hf _ hx
      · exact le_rfl
    nlinarith only [h₁,h₂,h t]
  have hu : (∑ x ∈ B, f x) ≤ 2 * ∑ x ∈ B, g x := by
    unfold g
    linarith only [cut b l f B,cut a l (away l b f) B,paid hf b l a,hc b,hc a]
  have hs (x : Site) (_ : x ∈ B) : (m:ℝ) * ballMass B l g x ≤ (∑ y ∈ B, g y)/2 := by
    have h₁ : ballMass B l g x ≤ ballMass B l f x :=
      (paid (away_pos l b hf) a l x).trans (paid hf b l x)
    linarith only [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) m),h x,hu]
  refine (pow_le_pow_left₀ (Finset.sum_nonneg hf) hu m).trans ?_
  rw [mul_pow,show (4:ℝ) = 2*2 by norm_num,mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (many_tuples (away_pos l a (away_pos l b hf)) hs) (by positivity)

theorem separate (hL : 1 ≤ L) (hl : 1 ≤ l) (hm : 0 < m)
    (hf : ∀ x ∈ cube o (L*(2*l)), 0 ≤ f x) (a b : Site) :
    (∑ x ∈ cube o (L*(2*l)), f x)^m ≤
      penalty m * (∑ i : Fin 3 → Fin L, (∑ x ∈ cell o (2*l) i, f x)^m) +
      4^m * tuples (cube o (L*(2*l))) m l (away l a (away l b f)) := by
  let F := fun i : Fin 3 → Fin L => ∑ x ∈ cell o (2*l) i, f x
  have hp (i) : 0 ≤ F i := Finset.sum_nonneg fun x hx =>
    hf x (child_cube_subset _ _ _ hx)
  by_cases hb : ∀ y, 4*m*ballMass (cube o (L*(2*l))) l f y ≤ ∑ x ∈ cube o (L*(2*l)), f x
  · exact (exterior hm hf a b hb).trans (le_add_of_nonneg_left
      (mul_nonneg (by unfold penalty; positivity)
        (Finset.sum_nonneg fun i _ => pow_nonneg (hp i) _)))
  push Not at hb
  obtain ⟨y,hy⟩ := hb
  obtain ⟨i,hi,hh⟩ := Finset.exists_max_image Finset.univ F
    ⟨fun _ => ⟨0,hL⟩,Finset.mem_univ _⟩
  have hu := ball_le (hp i) hl hf (fun j => hh j (Finset.mem_univ _)) y
  have hv : (∑ x ∈ cube o (L*(2*l)), f x) ≤ 108*m*F i := by
    linarith only [hy,mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) m)]
  have hs := pow_le_pow_left₀ (Finset.sum_nonneg hf) hv m
  rw [mul_pow] at hs
  exact hs.trans ((mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun j => F j ^ m)
    (fun j _ => pow_nonneg (hp j) _) hi) (by positivity)).trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity)
        (tuples_nonneg (away_pos l a (away_pos l b hf)) m l))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Power
end
