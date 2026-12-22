module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Grid.Cell

/-! Exclude the endpoint before sampling mutually separated marks.
A failure of separation is paid for by one child, with a factor
independent of the number of children. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative

open Encounter NearLeg
open scoped Classical

variable {B : Finset Site} {l m L : ℕ} {f : Site → ℝ} {o : Site}

def away (l : ℕ) (t : Site) (f : Site → ℝ) (x : Site) :=
  if (l:ℝ) ≤ dist x t then f x else 0

theorem away_pos (l : ℕ) (t : Site) (hf : ∀ x ∈ B, 0 ≤ f x) :
    ∀ x ∈ B, 0 ≤ away l t f x := by
  intro x hx
  unfold away
  split
  · exact hf _ hx
  · exact le_rfl

theorem light (hm : 0 < m) (hf : ∀ x ∈ B, 0 ≤ f x) (t : Site)
    (h : ∀ x : Site, 4*m * ballMass B l f x ≤ ∑ x ∈ B, f x) :
    (∑ x ∈ B, f x)^m ≤ 4^m * tuples B m l (away l t f) := by
  have h₁ : (∑ x ∈ B, f x) = (∑ x ∈ B, away l t f x) + ballMass B l f t := by
    rw [ballMass,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases he : (l:ℝ) ≤ dist x t
    · simp [away,he]
    · simp [away,he,not_le.mp he]
  have h₂ : 0 ≤ ballMass B l f t := by
    unfold ballMass
    refine Finset.sum_nonneg fun x hx => ?_
    split
    · exact hf _ hx
    · exact le_rfl
  have h₃ : (∑ x ∈ B, f x) ≤ 2 * ∑ x ∈ B, away l t f x := by
    have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
    linarith only [h t,h₁,h₂,mul_le_mul_of_nonneg_right hm' h₂]
  have hh : ∀ x ∈ B, (m:ℝ) * ballMass B l (away l t f) x ≤ (∑ y ∈ B, away l t f y)/2 := by
    intro x _
    have ha : ballMass B l (away l t f) x ≤ ballMass B l f x := by
      refine Finset.sum_le_sum fun y hy => ?_
      by_cases he : (l:ℝ) ≤ dist y t
      · simp [away,he]
      simp only [away,ite_eq_right he,ite_self]
      split
      · exact hf _ hy
      · exact le_rfl
    linarith only [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) m),h x,h₃]
  refine (pow_le_pow_left₀ (Finset.sum_nonneg hf) h₃ m).trans ?_
  rw [mul_pow,show (4:ℝ) = 2*2 by norm_num,mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (many_tuples (away_pos l t hf) hh) (by positivity)

def penalty (m : ℕ) := (108 * (m:ℝ))^m

theorem split (hL : 1 ≤ L) (hl : 1 ≤ l) (hm : 0 < m)
    (hf : ∀ x ∈ cube o (L*(2*l)), 0 ≤ f x) (t : Site) :
    (∑ x ∈ cube o (L*(2*l)), f x)^m ≤
      penalty m * (∑ i : Fin 3 → Fin L, (∑ x ∈ cell o (2*l) i, f x)^m) +
      4^m * tuples (cube o (L*(2*l))) m l (away l t f) := by
  let F := fun i : Fin 3 → Fin L => ∑ x ∈ cell o (2*l) i, f x
  have hp (i) : 0 ≤ F i := Finset.sum_nonneg fun x hx =>
    hf x (child_cube_subset _ _ _ hx)
  by_cases hb : ∀ y, 4*m*ballMass (cube o (L*(2*l))) l f y ≤ ∑ x ∈ cube o (L*(2*l)), f x
  · exact (light hm hf t hb).trans (le_add_of_nonneg_left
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
        (tuples_nonneg (away_pos l t hf) m l))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative
end
