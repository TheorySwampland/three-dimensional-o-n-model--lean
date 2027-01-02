module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Collision
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single real parameter avoids all near collisions on two annuli of different physical size. The fourth-order exclusion width carries a fixed scale factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Similar

open Set Metric Filter
open Refined.Congruence (Test count)
open Refined.Dyadic (step Spaced)
open scoped Classical Topology

variable {s α b i o t t' a a' q m R R' : ℝ} {c : ℂ}
    {K K' : Finset (ℂ × ℝ)} {j k : ℕ}

theorem dodge {ι : Type} [Fintype ι] {P : ι → ℝ → Prop} {L : ℝ}
    (hs : 0 < s) (hl : 0 < L) (hc : (Fintype.card ι:ℝ)*s^3 ≤ 1/(5*L))
    (h : ∀ i b t, P i b → P i t → |b-t| ≤ 4*L*s^4) :
    ∃ b ∈ Icc s (2*s), ∀ i, ¬P i b := by
  let N := Fintype.card ι
  let v (j : Fin (N+1)) := s + (j.val:ℝ)*(5*L*s^4)
  have hh := (le_div_iff₀ (by positivity : 0 < 5*L)).mp hc
  have hv (j : Fin (N+1)) : v j ∈ Icc s (2*s) := by
    have hj : (j.val:ℝ) ≤ Fintype.card ι := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    unfold v
    refine ⟨le_add_of_nonneg_right (by positivity),?_⟩
    linarith only [mul_le_mul_of_nonneg_right hj (by positivity : 0 ≤ 5*L*s^4),
      mul_le_mul_of_nonneg_right hh hs.le]
  by_contra! hn
  choose f hf using fun j => hn (v j) (hv j)
  obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by rw [Fintype.card_fin]; exact Nat.lt_succ_self _)
  have ht := hf i
  rw [he] at ht
  have hw := abs_le.mp (h _ _ _ ht (hf j))
  unfold v at hw
  have hp : 0 < L*s^4 := by positivity
  rcases hij.lt_or_gt with hh|hh
  · have hi : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt hh
    linarith only [hp,hw.1,mul_le_mul_of_nonneg_right hi hp.le]
  have hi : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast Nat.succ_le_of_lt hh
  linarith only [hp,hw.2,mul_le_mul_of_nonneg_right hi hp.le]

theorem count_two (K K' : Finset (ℂ × ℝ)) (hα : 0 < α) (hs : 0 < s)
    (h₁ : s ≤ 1) (h₂ : α*s ≤ 1) :
    (Fintype.card (Test s K ⊕ Test (α*s) K'):ℝ)*s^3 ≤
      ((K.card+39:ℝ)*39 + (K'.card+39:ℝ)*39/α^2)*s := by
  have hh : (Fintype.card (Test (α*s) K'):ℝ)*s^2 ≤ (K'.card+39:ℝ)*39/α^2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hα)]
    exact le_trans (le_of_eq (by ring : _ = (Fintype.card (Test (α*s) K'):ℝ)*(α*s)^2))
      (count (mul_pos hα hs) h₂ K')
  rw [Fintype.card_sum,Nat.cast_add,pow_succ,← mul_assoc,add_mul]
  exact mul_le_mul_of_nonneg_right (add_le_add (count hs h₁ K) hh) hs.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Similar
end
