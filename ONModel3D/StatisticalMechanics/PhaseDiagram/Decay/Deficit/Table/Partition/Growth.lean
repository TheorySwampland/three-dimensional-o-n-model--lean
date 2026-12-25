module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition.Change
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Growth of the norms with the power one third of the factorial, stable under
products, and the change of the names of the slots. slow/stitch.md (2), (9). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition

open Finset
open Series
open Tensor (cumulant joint)

variable {J V Ω : Type} [DecidableEq J]

/-- The factor `n^(n/3)`. -/
def third (n : ℕ) : ℝ := (n : ℝ) ^ ((n : ℝ) / 3)

theorem third_nonneg (n : ℕ) : 0 ≤ third n := by unfold third; positivity

theorem one_le_third (n : ℕ) : 1 ≤ third n := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simp [third]
  · exact Real.one_le_rpow (by exact_mod_cast h) (by positivity)

theorem third_mul (m n : ℕ) : third m * third n ≤ third (m + n) := by
  rcases Nat.eq_zero_or_pos (m + n) with h | h
  · obtain ⟨rfl, rfl⟩ : m = 0 ∧ n = 0 := by omega
    simp [third]
  have p : (0:ℝ) < ((m + n : ℕ) : ℝ) := by exact_mod_cast h
  calc _ ≤ ((m + n : ℕ) : ℝ) ^ ((m:ℝ) / 3) * ((m + n : ℕ) : ℝ) ^ ((n:ℝ) / 3) := by
        unfold third
        gcongr <;> omega
    _ = _ := by
        rw [← Real.rpow_add p, third]
        congr 1
        push_cast; ring

/-- The norms of the blocks with at most `j` slots are at most `a` times the factors `t` of
the slots and the power one third of the factorial. -/
def Grows (F : Series J ℝ) (a : ℝ) (t : J → ℝ) (j : ℕ) : Prop :=
  ∀ A : Finset J, #A ≤ j → 0 ≤ F A ∧ F A ≤ a * (∏ i ∈ A, t i) * third #A

theorem Grows.mul {F G : Series J ℝ} {a a' : ℝ} {t : J → ℝ} {j : ℕ} (hF : Grows F a t j)
    (hG : Grows G a' t j) (ha : 0 ≤ a) (ha' : 0 ≤ a') (ht : ∀ i, 0 ≤ t i) :
    Grows (F * G) (a * a') (fun i => 2 * t i) j := by
  intro A hA
  have hS (S) (h : S ∈ A.powerset) : #S ≤ j ∧ #(A \ S) ≤ j :=
    ⟨(card_le_card (mem_powerset.1 h)).trans hA, (card_le_card sdiff_subset).trans hA⟩
  constructor
  · exact sum_nonneg fun S h => mul_nonneg (hF S (hS S h).1).1 (hG _ (hS S h).2).1
  have pt (B : Finset J) : 0 ≤ ∏ i ∈ B, t i := prod_nonneg fun i _ => ht i
  have term (S) (h : S ∈ A.powerset) :
      F S * G (A \ S) ≤ a * a' * (∏ i ∈ A, t i) * third #A := by
    have h' := mem_powerset.1 h
    calc _ ≤ (a * (∏ i ∈ S, t i) * third #S) * (a' * (∏ i ∈ A \ S, t i) * third #(A \ S)) :=
          mul_le_mul (hF S (hS S h).1).2 (hG _ (hS S h).2).2 (hG _ (hS S h).2).1
            (mul_nonneg (mul_nonneg ha (pt S)) (third_nonneg _))
      _ = a * a' * ((∏ i ∈ A \ S, t i) * ∏ i ∈ S, t i) * (third #S * third #(A \ S)) := by ring
      _ ≤ a * a' * ((∏ i ∈ A \ S, t i) * ∏ i ∈ S, t i) * third (#S + #(A \ S)) :=
          mul_le_mul_of_nonneg_left (third_mul _ _)
            (mul_nonneg (mul_nonneg ha ha') (mul_nonneg (pt _) (pt _)))
      _ = _ := by rw [prod_sdiff h', add_comm, card_sdiff_add_card_eq_card h']
  refine (sum_le_sum term).trans (le_of_eq ?_)
  rw [sum_const, card_powerset, nsmul_eq_mul, prod_mul_distrib, prod_const]
  push_cast; ring

omit [DecidableEq J] in
theorem Grows.mono {F : Series J ℝ} {a : ℝ} {t t' : J → ℝ} {j : ℕ} (h : Grows F a t j)
    (ha : 0 ≤ a) (ht : ∀ i, 0 ≤ t i) (ht' : ∀ i, t i ≤ t' i) : Grows F a t' j := fun A hA =>
  ⟨(h A hA).1, (h A hA).2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (prod_le_prod₀ (fun i _ => ht i) fun i _ => ht' i) ha) (third_nonneg _))⟩

theorem mul_le_mul_series {F F' G G' : Series J ℝ} {A : Finset J} (hF : ∀ S ⊆ A, F S ≤ F' S)
    (hG : ∀ S ⊆ A, G S ≤ G' S) (hF' : ∀ S ⊆ A, 0 ≤ F' S) (hG0 : ∀ S ⊆ A, 0 ≤ G S) :
    (F * G) A ≤ (F' * G') A :=
  sum_le_sum fun S hS => mul_le_mul (hF S (mem_powerset.1 hS)) (hG _ sdiff_subset)
    (hG0 _ sdiff_subset) (hF' S (mem_powerset.1 hS))

variable [Fintype V]

theorem act_relabel {I I' : Type} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
    (e : I' ≃ I) (M : I → V → V → ℝ) {T : (I → V) → ℝ} {T' : (I' → V) → ℝ}
    (h : ∀ y : I → V, T' (y ∘ e) = T y) (x : I → V) :
    act (fun i => M (e i)) T' (x ∘ e) = act M T x := by
  rw [act, act, ← Equiv.sum_comp (e.symm.arrowCongr (Equiv.refl V))]
  refine sum_congr rfl fun y _ => ?_
  have k : (e.symm.arrowCongr (Equiv.refl V)) y = y ∘ e := by ext i; simp [Equiv.arrowCongr]
  rw [k, h]
  congr 1
  exact Equiv.prod_comp e fun i => M i (x i) (y i)

theorem size_relabel {I I' : Type} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
    (e : I' ≃ I) (M : I → V → V → ℝ) {T : (I → V) → ℝ} {T' : (I' → V) → ℝ}
    (h : ∀ y : I → V, T' (y ∘ e) = T y) :
    size (act M T) = size (act (fun i => M (e i)) T') := by
  rw [← size_equiv (e.symm.arrowCongr (Equiv.refl V)) (act (fun i => M (e i)) T')]
  congr 1
  ext x
  have k : (e.symm.arrowCongr (Equiv.refl V)) x = x ∘ e := by ext i; simp [Equiv.arrowCongr]
  rw [k, act_relabel e M h]

omit [Fintype V] in
theorem removed_equiv {I : Type} [Fintype I] [DecidableEq I] [Fintype J] (p : ℕ → Prop)
    [DecidablePred p] (E : (Ω → ℝ) → ℝ) (Q : V → Ω → ℝ) (e : I ≃ J) (x : J → V) :
    removed p E Q (x ∘ e) = removed p E Q x := by
  ext ω
  have := removed_map p E Q e.toEmbedding x ω
  rw [map_univ_equiv] at this
  exact this.symm

/-- The matrices in the slots, `L` in one slot and `H` in the others. -/
def marked {I : Type} [DecidableEq I] (H L : V → V → ℝ) (a : I) : I → V → V → ℝ :=
  Function.update (fun _ => H) a L

/-- The factors of the slots. -/
def factor {I : Type} [DecidableEq I] (b θ : ℝ) (a i : I) : ℝ := if i = a then θ * b else b

omit [Fintype V] in
theorem prod_factor (b θ : ℝ) (a : J) (A : Finset J) :
    ∏ i ∈ A, factor b θ a i = (if a ∈ A then θ else 1) * b ^ #A := by
  have e (i : J) : factor b θ a i = (if i = a then θ else 1) * b := by
    unfold factor; split_ifs <;> simp
  simp only [e, prod_mul_distrib, prod_const, prod_ite_eq']

/-- A family with the values of one table for every number of slots, bounded for the matrices
in the slots. -/
theorem mass_marked {K : Family J V} {A : Finset J} {T : (Fin #A → V) → ℝ}
    (hT : ∀ (e : Fin #A ≃ {i // i ∈ A}) (y : {i // i ∈ A} → V), T (y ∘ e) = K A y)
    {H L : V → V → ℝ} {a : J} {c θ : ℝ}
    (h0 : size (act (fun _ => H) T) ≤ c) (h1 : ∀ k, size (act (marked H L k) T) ≤ θ * c) :
    (K.act (marked H L a)).mass A ≤ (if a ∈ A then θ else 1) * c := by
  let e := (A.equivFin).symm
  rw [Family.mass, Family.act, size_relabel e _ (hT e)]
  split_ifs with h
  · have : (fun k => marked H L a (e k).1) = marked H L (e.symm ⟨a, h⟩) := by
      ext k : 1
      by_cases q : k = e.symm ⟨a, h⟩
      · subst q; simp [marked]
      · have q' : (e k).1 ≠ a := fun z => q (by rw [Equiv.eq_symm_apply]; exact Subtype.ext z)
        rw [marked, marked, Function.update_of_ne q', Function.update_of_ne q]
    rw [this]; exact h1 _
  · have : (fun k => marked H L a (e k).1) = fun _ => H := by
      ext k : 1
      exact Function.update_of_ne (fun z : (e k).1 = a => h (z ▸ (e k).2)) _ _
    rw [this, one_mul]; exact h0

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition
end
