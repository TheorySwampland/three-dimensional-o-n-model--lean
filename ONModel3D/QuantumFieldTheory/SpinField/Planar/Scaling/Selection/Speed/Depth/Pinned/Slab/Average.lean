module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Slab.Overlap
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The average of one slab over a range of time shifts comparable to its
length. The norm of the slab is controlled by that of the average, so the
lower bound at every shift can be stated with the average alone. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Slab.Glued

open Finset
open scoped InnerProductSpace

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {s : ℕ} {E : ℝ}
    {U : ℤ → H →ₗᵢ[ℝ] H} {h : ℕ → H}

theorem flip (g : Glued U h s E) (n : ℤ) (x y : H) : ⟪x,U n y⟫_ℝ = ⟪y,U (-n) x⟫_ℝ := by
  rw [← (U (-n)).inner_map_map,← g.add,neg_add_cancel,g.zero,real_inner_comm]

theorem all_int (g : Glued U h s E) (hp : Separated U h s E) (n : ℤ) :
    -(5120 * unit h s E) ≤ ⟪h s,U n (h s)⟫_ℝ := by
  obtain ⟨m,rfl | rfl⟩ := n.eq_nat_or_neg
  · exact g.all hp m
  · rw [g.flip,neg_neg]
    exact g.all hp m

theorem short_int (g : Glued U h s E) (hp : Separated U h s E) {n : ℤ} (hn : 2*|n| ≤ s) :
    ‖h s‖^2/8 - 5120 * unit h s E ≤ ⟪h s,U n (h s)⟫_ℝ := by
  obtain ⟨m,rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [Nat.abs_cast] at hn
    exact g.short hp (by omega)
  · rw [abs_neg,Nat.abs_cast] at hn
    rw [g.flip,neg_neg]
    exact g.short hp (by omega)

/-- Two independent positions are often close to each other. -/
private theorem close_mass [Fintype I] {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (hs : 2 ≤ s) (h1 : (∑ i, w i) = 1)
    {a : I → ℤ} {b : ℤ} (ha : ∀ i, b ≤ a i ∧ a i ≤ b+4*s) :
    1/13 ≤ ∑ i, ∑ j, if 2*|a j-a i| ≤ s then w i * w j else 0 := by
  classical
  let d : ℤ := (s/2 : ℕ)
  have hd : 1 ≤ d ∧ 2*d ≤ s ∧ (s:ℤ) ≤ 3*d := by omega
  let q (i : I) : ℕ := ((a i-b)/d).toNat
  have hq (i : I) : q i ∈ range 13 := by
    have h₁ : (a i-b)/d ≤ 12 := Int.ediv_le_of_le_mul (by omega) (by have := (ha i).2; omega)
    rw [mem_range]
    change ((a i-b)/d).toNat < 13
    omega
  have near (i j : I) (h : q i = q j) : 2*|a j-a i| ≤ s := by
    have h₁ : 0 ≤ (a i-b)/d := Int.ediv_nonneg (by have := (ha i).1; omega) (by omega)
    have h₂ : 0 ≤ (a j-b)/d := Int.ediv_nonneg (by have := (ha j).1; omega) (by omega)
    change ((a i-b)/d).toNat = ((a j-b)/d).toNat at h
    have h₃ : (a i-b)/d = (a j-b)/d := by omega
    have e₁ := Int.mul_ediv_add_emod (a i-b) d
    have e₂ := Int.mul_ediv_add_emod (a j-b) d
    have b₁ := Int.emod_nonneg (a i-b) (show d ≠ 0 by omega)
    have b₂ := Int.emod_nonneg (a j-b) (show d ≠ 0 by omega)
    have b₃ := Int.emod_lt_of_pos (a i-b) (show 0 < d by omega)
    have b₄ := Int.emod_lt_of_pos (a j-b) (show 0 < d by omega)
    rw [h₃] at e₁
    have : |a j-a i| ≤ d := abs_le.mpr ⟨by linarith only [e₁,e₂,b₁,b₂,b₃,b₄],by linarith only [e₁,e₂,b₁,b₂,b₃,b₄]⟩
    omega
  let p (k : ℕ) := ∑ i, if q i = k then w i else 0
  have hp : (∑ k ∈ range 13, p k) = 1 := by
    rw [← h1,sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_ite_eq (range 13) (q i),ite_eq_left (hq i)]
  have hc := sq_sum_le_card_mul_sum_sq (s := range 13) (f := p)
  rw [hp,card_range] at hc
  have hs' : (∑ k ∈ range 13, p k^2) ≤ ∑ i, ∑ j, if 2*|a j-a i| ≤ s then w i * w j else 0 := by
    have e (k : ℕ) : p k^2 = ∑ i, ∑ j, (if q i = k then w i else 0) * (if q j = k then w j else 0) := by
      rw [sq,sum_mul_sum]
    simp only [e]
    rw [sum_comm]
    refine sum_le_sum fun i _ => ?_
    rw [sum_comm]
    refine sum_le_sum fun j _ => ?_
    simp only [ite_mul,zero_mul]
    rw [sum_ite_eq (range 13) (q i),ite_eq_left (hq i)]
    by_cases hh : q j = q i
    · rw [ite_eq_left hh,ite_eq_left (near i j hh.symm)]
    · rw [ite_eq_right hh,mul_zero]
      split
      · exact mul_nonneg (hw i) (hw j)
      · exact le_rfl
  norm_num at hc
  linarith only [hc,hs']

variable [Fintype I] {w : I → ℝ} {a : I → ℤ} {b : ℤ}

/-- A vector close to the average of the slab over shifts in a range of
length at most four times the length of the slab. -/
theorem average (g : Glued U h s E) (hp : Separated U h s E) (hs : 2 ≤ s) (hw : ∀ i, 0 ≤ w i)
    (h1 : (∑ i, w i) = 1) (ha : ∀ i, b ≤ a i ∧ a i ≤ b+4*s) {x : H}
    (hx : ‖x - ∑ i, w i • U (a i) (h s)‖ ≤ E) (n : ℤ) :
    -(10^10 * (E * (‖x‖+E))) ≤ ⟪x,U n x⟫_ℝ := by
  have hE := g.error_nonneg
  let y := ∑ i, w i • U (a i) (h s)
  let u := unit h s E
  have hu : u = E*‖h s‖ + E*E := by unfold u unit; ring
  have pair (n : ℤ) : ⟪y,U n y⟫_ℝ = ∑ i, ∑ j, w i * w j * ⟪h s,U (a j-a i+n) (h s)⟫_ℝ := by
    have hy : U n y = ∑ j, w j • U n (U (a j) (h s)) := by simp only [y,map_sum,map_smul]
    rw [hy,sum_inner]
    refine sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left,real_inner_smul_right,← (U (-a i)).inner_map_map,← g.add,← g.add,← g.add,neg_add_cancel,g.zero,
      show -a i+n+a j = a j-a i+n by ring]
    ring
  have mass : (∑ i, ∑ j, w i * w j) = 1 := by rw [← sum_mul_sum,h1,one_mul]
  have below (n : ℤ) : -(5120*u) ≤ ⟪y,U n y⟫_ℝ := by
    rw [pair,show -(5120*u) = ∑ i, ∑ j, w i * w j * -(5120*u) by simp only [← sum_mul]; rw [mass,one_mul]]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (g.all_int hp _) (mul_nonneg (hw i) (hw j))
  have square : ‖h s‖^2/104 - 5120*u ≤ ‖y‖^2 := by
    have hc := close_mass hw hs h1 ha
    have h₀ : ‖y‖^2 = ∑ i, ∑ j, w i * w j * ⟪h s,U (a j-a i) (h s)⟫_ℝ := by
      have := pair 0
      rw [g.zero,real_inner_self_eq_norm_sq] at this
      simpa only [add_zero] using this
    have h₁ : (∑ i, ∑ j, ((if 2*|a j-a i| ≤ s then w i * w j else 0) * (‖h s‖^2/8) + w i * w j * -(5120*u))) ≤ ‖y‖^2 := by
      rw [h₀]
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      have hij := mul_nonneg (hw i) (hw j)
      by_cases hh : 2*|a j-a i| ≤ s
      · rw [ite_eq_left hh,← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ hij
        have := g.short_int hp hh
        change _ - 5120*u ≤ _ at this
        linarith only [this]
      · rw [ite_eq_right hh,zero_mul,zero_add]
        exact mul_le_mul_of_nonneg_left (g.all_int hp _) hij
    simp only [sum_add_distrib,← sum_mul] at h₁
    rw [mass] at h₁
    have h₂ := mul_le_mul_of_nonneg_right hc (show 0 ≤ ‖h s‖^2/8 by positivity)
    linarith only [h₁,h₂]
  have hM := norm_nonneg (h s)
  have hY := norm_nonneg y
  have big : ‖h s‖ ≤ 11*‖y‖ + 532481*E := by
    by_contra hn
    push Not at hn
    rw [hu] at square
    nlinarith only [square,hn,hE,hM,hY,mul_nonneg hE hM,mul_nonneg hE hY,mul_nonneg hE hE,
      mul_le_mul_of_nonneg_left hn.le hY,mul_le_mul_of_nonneg_left hn.le hE,mul_le_mul_of_nonneg_left hn.le hM]
  have hy : ‖y‖ ≤ ‖x‖+E := by
    have h' := norm_sub_le x (x-y)
    rw [sub_sub_cancel] at h'
    linarith only [h',hx]
  have hx' : ‖U n x - U n y‖ ≤ E := by rwa [← map_sub,(U n).norm_map]
  have h₁ := below n
  have e : ⟪x,U n x⟫_ℝ = ⟪y,U n y⟫_ℝ + ⟪x-y,U n x⟫_ℝ + ⟪y,U n x-U n y⟫_ℝ := by
    simp only [inner_sub_left,inner_sub_right]
    ring
  have h₂ : |⟪x-y,U n x⟫_ℝ| ≤ E*‖x‖ := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [(U n).norm_map]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  have h₃ : |⟪y,U n x-U n y⟫_ℝ| ≤ (‖x‖+E)*E :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hy hx' (norm_nonneg _) (add_nonneg (norm_nonneg _) hE))
  have h₄ := (abs_le.mp h₂).1
  have h₅ := (abs_le.mp h₃).1
  have h₆ := mul_le_mul_of_nonneg_left big hE
  have h₇ := mul_le_mul_of_nonneg_left hy hE
  rw [hu] at h₁
  rw [e]
  nlinarith only [h₁,h₄,h₅,h₆,h₇,mul_nonneg hE hE,mul_nonneg hE (norm_nonneg x)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Slab.Glued
