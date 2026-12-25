module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! The choice of two different places from two triangle inequalities,
large-charge/labelexchange.md, the end of the proof of (5). -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Swap

/-- A positive number bounded by a sum is bounded by a multiple of one of the terms. -/
theorem exists_large {ι : Type*} {t : Finset ι} {V κ m : ℝ} {x : ι → ℝ} (hV : 0 < V) (hκ : 0 ≤ κ)
    (hm : (t.card : ℝ) ≤ m) (hx : ∀ l ∈ t, 0 ≤ x l) (h : V ≤ κ * ∑ l ∈ t, x l) :
    ∃ l ∈ t, V ≤ κ * m * x l := by
  rcases t.eq_empty_or_nonempty with rfl | ht
  · simp only [Finset.sum_empty, mul_zero] at h
    exact absurd h hV.not_ge
  obtain ⟨l, hl, hmax⟩ := t.exists_max_image x ht
  refine ⟨l, hl, h.trans ?_⟩
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hκ
  calc ∑ r ∈ t, x r ≤ t.card • x l := Finset.sum_le_card_nsmul _ _ _ hmax
    _ = t.card * x l := nsmul_eq_mul _ _
    _ ≤ m * x l := mul_le_mul_of_nonneg_right hm (hx l hl)

/-- Two triangle inequalities remove the loss of two independent choices. -/
theorem exists_pair {ι : Type*} [DecidableEq ι] {s : Finset ι} (hs : s.Nonempty) {U V κ : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hκ : 0 ≤ κ) {C : ι → ℝ} {D E : ι → ι → ℝ}
    (hC : ∀ j ∈ s, 0 ≤ C j) (hD : ∀ j ∈ s, ∀ l ∈ s, j ≠ l → 0 ≤ D j l)
    (hE : ∀ j ∈ s, ∀ l ∈ s, j ≠ l → 0 ≤ E j l)
    (h1 : ∀ j ∈ s, V ≤ κ * ∑ l ∈ s.erase j, D j l * C l)
    (h2 : ∀ j ∈ s, U ≤ κ * ∑ l ∈ s.erase j, E j l * C l)
    (tD : ∀ j ∈ s, ∀ l ∈ s, ∀ r ∈ s, j ≠ l → j ≠ r → l ≠ r → D j l ≤ D j r + D l r)
    (tE : ∀ j ∈ s, ∀ l ∈ s, ∀ r ∈ s, j ≠ l → j ≠ r → l ≠ r → E j r ≤ E j l + E l r) :
    ∃ j ∈ s, ∃ l ∈ s, j ≠ l ∧ U * V ≤ 4 * (κ * s.card) ^ 2 * (D j l * E j l * (C j * C l)) := by
  obtain ⟨j, hj, hmax⟩ := s.exists_max_image C hs
  have hm : ((s.erase j).card : ℝ) ≤ s.card := by exact_mod_cast Finset.card_erase_le
  have sub : ∀ l ∈ s.erase j, l ∈ s := fun l hl => Finset.mem_of_mem_erase hl
  obtain ⟨l, hl, hl'⟩ := exists_large hV hκ hm
    (fun l hl => mul_nonneg (hD j hj l (sub l hl) (Finset.ne_of_mem_erase hl).symm)
      (hC l (sub l hl))) (h1 j hj)
  obtain ⟨r, hr, hr'⟩ := exists_large hU hκ hm
    (fun l hl => mul_nonneg (hE j hj l (sub l hl) (Finset.ne_of_mem_erase hl).symm)
      (hC l (sub l hl))) (h2 j hj)
  have jl := (Finset.ne_of_mem_erase hl).symm
  have jr := (Finset.ne_of_mem_erase hr).symm
  replace hl := sub l hl
  replace hr := sub r hr
  have cj := hC j hj
  have cl := hC l hl
  have cr := hC r hr
  have main : U * V ≤ (κ * s.card) ^ 2 * (D j l * E j r * (C l * C r)) := by
    refine (mul_le_mul hr' hl' hV.le (hU.le.trans hr')).trans_eq ?_
    ring
  have final : ∀ {x : ℝ}, D j l * E j r * (C l * C r) ≤ 4 * x →
      U * V ≤ 4 * (κ * s.card) ^ 2 * x := fun {x} h => main.trans
    ((mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq (by ring))
  have djl := hD j hj l hl jl
  have djr := hD j hj r hr jr
  have ejl := hE j hj l hl jl
  have ejr := hE j hj r hr jr
  by_cases c1 : D j l ≤ 2 * D j r
  · refine ⟨j, hj, r, hr, jr, final ?_⟩
    calc D j l * E j r * (C l * C r) ≤ 2 * D j r * E j r * (C j * C r) := by
          gcongr; exact hmax l hl
      _ ≤ _ := by
          have : 0 ≤ D j r * E j r * (C j * C r) := by positivity
          linarith
  by_cases c2 : E j r ≤ 2 * E j l
  · refine ⟨j, hj, l, hl, jl, final ?_⟩
    calc D j l * E j r * (C l * C r) ≤ D j l * (2 * E j l) * (C l * C j) := by
          gcongr; exact hmax r hr
      _ ≤ _ := by
          have : 0 ≤ D j l * E j l * (C j * C l) := by positivity
          linarith
  have lr : l ≠ r := by
    rintro rfl
    exact c1 (by linarith)
  have dlr := hD l hl r hr lr
  have elr := hE l hl r hr lr
  refine ⟨l, hl, r, hr, lr, final ?_⟩
  have b1 : D j l ≤ 2 * D l r := by linarith [tD j hj l hl r hr jl jr lr]
  have b2 : E j r ≤ 2 * E l r := by linarith [tE j hj l hl r hr jl jr lr]
  calc D j l * E j r * (C l * C r) ≤ 2 * D l r * (2 * E l r) * (C l * C r) := by gcongr
    _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Swap
end
