module

public import ONModel3D.StatisticalMechanics.Stiffness.Geometry.Row
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-! The Loomis--Whitney inequality on a cube of the lattice and the endpoint
Gagliardo inequality which follows from it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry

open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

variable {a x : Site} {n : ℕ} {i : Fin 3}

private theorem three_sum {α β γ : Type*} (I : Finset α) (J : Finset β) (K : Finset γ)
    {A : β → γ → ℝ} {B : α → γ → ℝ} {C : α → β → ℝ} (hA : ∀ s t, 0 ≤ A s t)
    (hB : ∀ r t, 0 ≤ B r t) (hC : ∀ r s, 0 ≤ C r s) :
    ∑ t ∈ K, ∑ p ∈ I ×ˢ J, √(A p.2 t * B p.1 t * C p.1 p.2) ≤
      √((∑ t ∈ K, ∑ s ∈ J, A s t) * (∑ t ∈ K, ∑ r ∈ I, B r t) * ∑ p ∈ I ×ˢ J, C p.1 p.2) := by
  have h (t : γ) : ∑ p ∈ I ×ˢ J, √(A p.2 t * B p.1 t * C p.1 p.2) ≤
      √(∑ s ∈ J, A s t) * √(∑ r ∈ I, B r t) * √(∑ p ∈ I ×ˢ J, C p.1 p.2) := by
    simp_rw [Real.sqrt_mul (mul_nonneg (hA _ _) (hB _ _))]
    refine (Real.sum_sqrt_mul_sqrt_le _ (fun p => mul_nonneg (hA _ _) (hB _ _))
      fun p => hC _ _).trans (le_of_eq ?_)
    congr 1
    rw [Finset.sum_product, ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => hA _ _),
      Finset.sum_mul_sum, Finset.sum_comm]
  refine (Finset.sum_le_sum fun t _ => h t).trans ?_
  rw [← Finset.sum_mul, Real.sqrt_mul (mul_nonneg (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => hA _ _) (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => hB _ _)), Real.sqrt_mul (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => hA _ _)]
  exact mul_le_mul_of_nonneg_right (Real.sum_sqrt_mul_sqrt_le _
    (fun t => Finset.sum_nonneg fun _ _ => hA _ _) fun t => Finset.sum_nonneg fun _ _ => hB _ _)
    (Real.sqrt_nonneg _)

private theorem cube_sum (F : Site → ℝ) : ∑ x ∈ cube a n, F x =
    ∑ t ∈ Finset.Ico (a 2) (a 2 + n), ∑ p ∈ Finset.Ico (a 0) (a 0 + n) ×ˢ
      Finset.Ico (a 1) (a 1 + n), F ![p.1, p.2, t] := by
  rw [← Finset.sum_product' (f := fun (t : ℤ) (p : ℤ × ℤ) => F ![p.1, p.2, t])]
  refine Finset.sum_nbij' (fun x => (x 2, (x 0, x 1))) (fun q => ![q.2.1, q.2.2, q.1])
    ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_product]
    exact ⟨coord_mem hx 2, coord_mem hx 0, coord_mem hx 1⟩
  · rintro ⟨t, r, s⟩ hq
    simp only [Finset.mem_product, Finset.mem_Ico] at hq
    refine mem_cube.mpr fun i => ?_
    fin_cases i
    · exact hq.2.1
    · exact hq.2.2
    · exact hq.1
  · intro x _
    ext i
    fin_cases i <;> rfl
  · intro q _
    rfl
  · intro x _
    congr 1
    ext i
    fin_cases i <;> rfl

/-- Three functions which each ignore one coordinate. -/
theorem loomis (hn : 0 < n) {g : Fin 3 → Site → ℝ} (hg : ∀ i x, 0 ≤ g i x)
    (hc : ∀ i x s, g i (Function.update x i s) = g i x) :
    ∑ x ∈ cube a n, √(g 0 x * g 1 x * g 2 x) ≤
      √((∑ x ∈ cube a n, g 0 x) / n * ((∑ x ∈ cube a n, g 1 x) / n) *
        ((∑ x ∈ cube a n, g 2 x) / n)) := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  let A (s t : ℤ) : ℝ := g 0 ![0,s,t]
  let B (r t : ℤ) : ℝ := g 1 ![r,0,t]
  let C (r s : ℤ) : ℝ := g 2 ![r,s,0]
  have h₀ (r s t : ℤ) : g 0 ![r,s,t] = A s t := by
    rw [← hc 0 _ 0]
    congr 1
    ext i
    fin_cases i <;> rfl
  have h₁ (r s t : ℤ) : g 1 ![r,s,t] = B r t := by
    rw [← hc 1 _ 0]
    congr 1
    ext i
    fin_cases i <;> rfl
  have h₂ (r s t : ℤ) : g 2 ![r,s,t] = C r s := by
    rw [← hc 2 _ 0]
    congr 1
    ext i
    fin_cases i <;> rfl
  have e₀ : (∑ x ∈ cube a n, g 0 x) / n = ∑ t ∈ Finset.Ico (a 2) (a 2 + n),
      ∑ s ∈ Finset.Ico (a 1) (a 1 + n), A s t := by
    rw [cube_sum, div_eq_iff hn', Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [h₀, Finset.sum_product, Finset.sum_const, nsmul_eq_mul, Ico_card]
    ring
  have e₁ : (∑ x ∈ cube a n, g 1 x) / n = ∑ t ∈ Finset.Ico (a 2) (a 2 + n),
      ∑ r ∈ Finset.Ico (a 0) (a 0 + n), B r t := by
    rw [cube_sum, div_eq_iff hn', Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [h₁, Finset.sum_product, Finset.sum_const, nsmul_eq_mul, Ico_card, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have e₂ : (∑ x ∈ cube a n, g 2 x) / n = ∑ p ∈ Finset.Ico (a 0) (a 0 + n) ×ˢ
      Finset.Ico (a 1) (a 1 + n), C p.1 p.2 := by
    rw [cube_sum, div_eq_iff hn']
    simp only [h₂, Finset.sum_const, nsmul_eq_mul, Ico_card]
    ring
  rw [e₀, e₁, e₂, cube_sum]
  simp only [h₀, h₁, h₂]
  exact three_sum _ _ _ (fun _ _ => hg _ _) (fun _ _ => hg _ _) fun _ _ => hg _ _

private theorem half_power {t : ℝ} (ht : 0 ≤ t) : t ^ (3/2:ℝ) = √(t^3) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht]
  norm_num

/-- The endpoint inequality with the mean of the function in place of a
boundary condition. -/
theorem gagliardo (hn : 0 < n) {f : Site → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ cube a n, f x ^ (3/2:ℝ) ≤
      ((∑ x ∈ cube a n, f x) / n + ∑ e ∈ bondsIn (cube a n), slope f e) ^ (3/2:ℝ) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let g (i : Fin 3) (x : Site) : ℝ :=
    (∑ t ∈ Finset.Ico (a i) (a i + n), f (Function.update x i t)) / n + row a n (slope f) i x
  let G : ℝ := (∑ x ∈ cube a n, f x) / n + ∑ e ∈ bondsIn (cube a n), slope f e
  have hg (i : Fin 3) (x : Site) : 0 ≤ g i x :=
    add_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ => hf _) hn'.le)
      (row_nonneg (slope_nonneg f) i x)
  have hle (i : Fin 3) {x : Site} (hx : x ∈ cube a n) : f x ≤ g i x := by
    have h : ∑ t ∈ Finset.Ico (a i) (a i + n), f x ≤ ∑ t ∈ Finset.Ico (a i) (a i + n),
        (f (Function.update x i t) + row a n (slope f) i x) := Finset.sum_le_sum fun t ht => by
      linarith [(abs_le.mp (oscillation hx ht f)).2]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, Ico_card, nsmul_eq_mul,
      nsmul_eq_mul] at h
    change f x ≤ _ / _ + _
    rw [div_add' _ _ _ hn'.ne', le_div_iff₀ hn']
    linarith
  have hs (i : Fin 3) : (∑ x ∈ cube a n, g i x) / n ≤ G := by
    rw [div_le_iff₀ hn', Finset.sum_add_distrib, ← Finset.sum_div, sum_update f i]
    have := sum_row_le (a := a) (n := n) (slope_nonneg f) i
    have he : (n:ℝ) * (∑ x ∈ cube a n, f x) / n = ∑ x ∈ cube a n, f x := by field_simp
    have he' : G * n = ∑ x ∈ cube a n, f x + n * ∑ e ∈ bondsIn (cube a n), slope f e := by
      simp only [G]
      field_simp
    rw [he, he']
    linarith
  have h₀ (i : Fin 3) : 0 ≤ (∑ x ∈ cube a n, g i x) / n :=
    div_nonneg (Finset.sum_nonneg fun _ _ => hg _ _) hn'.le
  have hG : 0 ≤ G := (h₀ 0).trans (hs 0)
  change _ ≤ G ^ (3/2:ℝ)
  rw [half_power hG]
  calc _ ≤ ∑ x ∈ cube a n, √(g 0 x * g 1 x * g 2 x) := Finset.sum_le_sum fun x hx => by
        rw [half_power (hf x), pow_succ, pow_two]
        have h01 := mul_le_mul (hle 0 hx) (hle 1 hx) (hf x) (hg 0 x)
        exact Real.sqrt_le_sqrt (mul_le_mul h01 (hle 2 hx) (hf x) (mul_nonneg (hg 0 x) (hg 1 x)))
    _ ≤ _ := loomis hn hg fun i x s => by
        simp only [g, Function.update_idem, row_update]
    _ ≤ _ := by
        rw [pow_succ, pow_two]
        exact Real.sqrt_le_sqrt (mul_le_mul (mul_le_mul (hs 0) (hs 1) (h₀ 1) hG) (hs 2) (h₀ 2)
          (mul_nonneg hG hG))

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry
end
