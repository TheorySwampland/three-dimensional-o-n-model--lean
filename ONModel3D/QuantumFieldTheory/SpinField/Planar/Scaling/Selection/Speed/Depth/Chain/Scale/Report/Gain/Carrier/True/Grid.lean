module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Border
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The sum of the corner readings of a block of cells is the corner
combination of the whole block, up to moments of order one. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Finset Function MeasureTheory StatisticalMechanics NonGaussian
open scoped Classical
local notation "Ω" => SpinConfiguration 2

/-- A function of start boxes which can be cut in each direction adds up
over the unit cells of a grid. -/
theorem grid_sum {β : Site → Site → ℝ}
    (hs : ∀ l r j a, β l r = β l (update r j a) + β (update l j a) r) :
    ∀ (a b : Site), (∀ j, a j ≤ b j + 1) → ∑ u ∈ cells a b, β u (fun j => u j + 1) =
      β a fun j => b j + 1 := by
  have hz (l r : Site) {j : Fin 3} (hj : l j = r j) : β l r = 0 := by
    have h := hs l r j (l j)
    rw [update_eq_self,hj,update_eq_self] at h
    linarith only [h]
  suffices h : ∀ (n : ℕ) (a b : Site), (∀ j, a j ≤ b j + 1) → (∑ j, (b j + 1 - a j)).toNat ≤ n →
      ∑ u ∈ cells a b, β u (fun j => u j + 1) = β a fun j => b j + 1 from
    fun a b hab => h _ a b hab le_rfl
  intro n
  induction n with
  | zero =>
    intro a b hab hn
    have h₀ : b 0 + 1 = a 0 := by
      rw [Fin.sum_univ_three] at hn
      have := hab 0
      have := hab 1
      have := hab 2
      omega
    rw [hz a _ (j := 0) h₀.symm]
    refine sum_eq_zero fun u hu => ?_
    have := mem_cells.mp hu 0
    omega
  | succ n ih =>
    intro a b hab hn
    by_cases he : ∃ j, b j + 1 = a j
    · obtain ⟨j,hj⟩ := he
      rw [hz a _ (j := j) hj.symm]
      refine sum_eq_zero fun u hu => ?_
      have := mem_cells.mp hu j
      omega
    have he' (j : Fin 3) : a j ≤ b j := by
      have := hab j
      have : b j + 1 ≠ a j := fun h => he ⟨j,h⟩
      omega
    by_cases hl : ∃ j, a j < b j
    · obtain ⟨j,hj⟩ := hl
      have hcut : cells a b = cells a (update b j (b j - 1)) ∪ cells (update a j (b j)) b := by
        ext u
        simp only [mem_union,mem_cells]
        constructor
        · intro h
          by_cases huj : u j = b j
          · right
            intro i
            by_cases hi : i = j
            · subst i
              rw [update_self]
              omega
            · rw [update_of_ne hi]
              exact h i
          · left
            intro i
            have := h j
            by_cases hi : i = j
            · subst i
              rw [update_self]
              omega
            · rw [update_of_ne hi]
              exact h i
        · rintro (h | h) i <;> have hi' := h i <;> by_cases hi : i = j
          · subst i
            rw [update_self] at hi'
            omega
          · rwa [update_of_ne hi] at hi'
          · subst i
            rw [update_self] at hi'
            omega
          · rwa [update_of_ne hi] at hi'
      have hd : Disjoint (cells a (update b j (b j - 1))) (cells (update a j (b j)) b) := by
        refine Finset.disjoint_left.mpr fun u h h' => ?_
        have h₁ := mem_cells.mp h j
        have h₂ := mem_cells.mp h' j
        rw [update_self] at h₁ h₂
        omega
      have hlen (x y : Site) (hxy : ∀ i, y i - x i ≤ b i - a i) (hj' : y j - x j < b j - a j)
          (hy : ∀ i, x i ≤ y i + 1) : (∑ i, (y i + 1 - x i)).toNat ≤ n := by
        have h₁ : ∑ i, (y i + 1 - x i) < ∑ i, (b i + 1 - a i) :=
          sum_lt_sum (fun i _ => by have := hxy i; omega) ⟨j,mem_univ j,by omega⟩
        have h₂ : 0 ≤ ∑ i, (y i + 1 - x i) := sum_nonneg fun i _ => by have := hy i; omega
        omega
      have hr' : (fun i => update b j (b j - 1) i + 1) = update (fun i => b i + 1) j (b j) := by
        funext i
        by_cases hi : i = j
        · subst i
          simp
        · simp [update_of_ne hi]
      have hb (i : Fin 3) : update b j (b j - 1) i ≤ b i ∧ b i - 1 ≤ update b j (b j - 1) i := by
        by_cases hi : i = j
        · subst i
          rw [update_self]
          omega
        · rw [update_of_ne hi]
          omega
      have ha (i : Fin 3) : a i ≤ update a j (b j) i ∧ update a j (b j) i ≤ b i := by
        have := he' i
        by_cases hi : i = j
        · subst i
          rw [update_self]
          omega
        · rw [update_of_ne hi]
          omega
      have hbj : update b j (b j - 1) j = b j - 1 := update_self ..
      have haj : update a j (b j) j = b j := update_self ..
      rw [hcut,sum_union hd,
        ih a _ (fun i => by have := hb i; have := he' i; omega)
          (hlen a _ (fun i => by have := hb i; omega) (by omega)
            fun i => by have := hb i; have := he' i; omega),
        ih _ b (fun i => by have := ha i; omega)
          (hlen _ b (fun i => by have := ha i; omega) (by omega)
            fun i => by have := ha i; omega),hr',← hs]
    · have hab' : a = b := funext fun j => le_antisymm (he' j) (not_lt.mp fun h => hl ⟨j,h⟩)
      subst hab'
      have hc : cells a a = {a} := by
        ext u
        rw [mem_cells,mem_singleton]
        exact ⟨fun h => funext fun j => le_antisymm (h j).2 (h j).1,fun h => h ▸ fun j => ⟨le_rfl,le_rfl⟩⟩
      rw [hc,sum_singleton]

/-- The lattice point of the index u in the grid of width s through o. -/
@[expose] def node (s : ℕ) (o u : Site) : Site := fun j => o j + s * u j

theorem wedge_grid (e : Fin 3 → Bool) (s : ℕ) (o t : Site) {a b : Site} (hab : ∀ j, a j ≤ b j + 1)
    (σ : Ω) : ∑ u ∈ cells a b, wedge e (node s o u) (fun j => node s o u j + s) t σ =
      wedge e (node s o a) (node s o fun j => b j + 1) t σ := by
  have h := grid_sum (β := fun l r => wedge e (node s o l) (node s o r) t σ) (fun l r j a => by
    have hu (x : Site) : node s o (update x j a) = update (node s o x) j (o j + s*a) := by
      funext i
      by_cases hi : i = j
      · subst i
        simp [node]
      · simp [node,update_of_ne hi]
    rw [hu,hu]
    exact wedge_split ..) a b hab
  refine (sum_congr rfl fun u _ => ?_).trans h
  refine congrArg (wedge e (node s o u) · t σ) (funext fun j => ?_)
  unfold node
  ring

variable {ν : ProbabilityMeasure Ω}

theorem tame_block (hν : IsFreeBoundaryState betaChi ν) (K : ℕ) : ∃ C : ℕ → ℝ, (∀ k, 0 ≤ C k) ∧
    ∀ (e : Fin 3 → Bool) (s S : ℕ) (o a b t : Site), 2 ≤ s → S ≤ K*s → (∀ j, a j ≤ b j) →
      Beyond e (node s o a) (node s o fun j => b j + 1) t s S →
      Tame ν.toMeasure C fun σ => ∑ u ∈ cells a b, corner s e (node s o u) σ -
        wedge e (node s o a) (node s o fun j => b j + 1) t σ := by
  obtain ⟨C,hC,hx⟩ := tame_beyond hν (K+2)
  refine ⟨fun k => (K:ℝ)^3*C k,fun k => by have := hC k; positivity,?_⟩
  intro e s S o a b t hs hS hab ht
  have he (σ : Ω) : ∑ u ∈ cells a b, corner s e (node s o u) σ -
      wedge e (node s o a) (node s o fun j => b j + 1) t σ = ∑ u ∈ cells a b, 1 *
        (wedge e (node s o u) (fun j => node s o u j + s) (reach s e (node s o u)) σ -
          wedge e (node s o u) (fun j => node s o u j + s) t σ) := by
    rw [← wedge_grid e s o t (fun j => by have := hab j; omega),← sum_sub_distrib]
    exact sum_congr rfl fun u _ => by rw [corner_wedge,one_mul]
  simp only [he]
  have hK (j : Fin 3) : b j - a j + 1 ≤ K := by
    have h₁ : s*(b j - a j + 1) ≤ (K:ℤ)*s := by
      have h := (ht j).2
      have h₂ : (S:ℤ) ≤ K*s := by exact_mod_cast hS
      cases hj : e j <;> simp only [hj,node,Bool.false_eq_true,ite_false,ite_true] at h <;>
        nlinarith only [h.1,h.2,h₂]
    have hs' : (0:ℤ) < s := by omega
    nlinarith only [h₁,hs']
  refine Tame.sum _ hC ?_ fun u hu => hx e _ _ _ _ s (max S (2*s)) hs ?_ ?_ ?_
  · simp only [abs_one,sum_const,nsmul_eq_mul,mul_one]
    have hc : (cells a b).card ≤ K^3 := by
      rw [cells,Fintype.card_piFinset]
      refine (prod_le_prod fun i _ => ?_).trans_eq (by rw [prod_const,card_univ,Fintype.card_fin])
      rw [Int.card_Icc]
      have := hK i
      omega
    exact_mod_cast hc
  · have : (K+2)*s = K*s+2*s := by ring
    omega
  · intro j
    dsimp only
    refine ⟨by omega,?_⟩
    have : ((2*s:ℕ):ℤ) ≤ ((max S (2*s):ℕ):ℤ) := by exact_mod_cast le_max_right _ _
    cases hj : e j <;> simp only [reach,hj,Bool.false_eq_true,ite_false,ite_true] <;> omega
  · intro j
    dsimp only
    refine ⟨by omega,?_⟩
    have hu' := mem_cells.mp hu j
    have h := (ht j).2
    have h₁ : (s:ℤ)*a j ≤ s*u j := mul_le_mul_of_nonneg_left hu'.1 (by omega)
    have h₂ : (s:ℤ)*u j ≤ s*b j := mul_le_mul_of_nonneg_left hu'.2 (by omega)
    have h₃ : ((S:ℕ):ℤ) ≤ ((max S (2*s):ℕ):ℤ) := by exact_mod_cast le_max_left _ _
    cases hj : e j <;> simp only [node,hj,Bool.false_eq_true,ite_false,ite_true,mul_add,mul_one]
      at h ⊢ <;> omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
