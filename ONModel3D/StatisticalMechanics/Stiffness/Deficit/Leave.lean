module

public import ONModel3D.StatisticalMechanics.Stiffness.Deficit.Embed
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Rim
import Mathlib.Tactic.Linarith

/-! The number of bonds which leave a column in a finite quotient. Every site
has six bonds, and every bond of the column is met twice, so the number is
the surface of the column. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Deficit

open FixedCenter.Large.Cylinder (Plate Bond source sink card_plate)

section Graph

variable {I E P K F : Type} [Fintype I] [Fintype E] [Fintype P] [Fintype K] [Fintype F]
  {u v : E → I} {u' v' : F → K} {J : E → ℝ} {e : K ⊕ P ≃ I} {ι : F → E}

open scoped Classical in
/-- The indicator of the first part. -/
def inner (e : K ⊕ P ≃ I) (x : I) : ℝ := ∑ k, if x = e (.inl k) then 1 else 0

omit [Fintype I] [Fintype P] in
theorem inner_inl (k : K) : inner e (e (.inl k)) = 1 := by
  classical
  simp [inner]

omit [Fintype I] [Fintype P] in
theorem inner_nonneg (x : I) : 0 ≤ inner e x := by
  classical
  exact Finset.sum_nonneg fun k _ => by split_ifs <;> norm_num

omit [Fintype P] in
theorem sum_inner [Fintype P] : ∑ x, inner e x = Fintype.card K := by
  classical
  simp only [inner]
  rw [Finset.sum_comm]
  simp

omit [Fintype I] [Fintype P] in
open scoped Classical in
theorem sum_load (J : E → ℝ) : ∑ k, load e u v J ι k =
    ∑ f, if f ∈ Set.range ι then 0 else J f * (inner e (u f) + inner e (v f)) := by
  simp only [load, inner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  split_ifs
  · simp
  · rw [← Finset.mul_sum, Finset.sum_add_distrib]

open scoped Classical in
/-- The edges with exactly one endpoint in the first part. -/
def leaving (e : K ⊕ P ≃ I) (u v : E → I) (ι : F → E) : Finset E :=
  Finset.univ.filter fun f => f ∉ Set.range ι ∧ (0 < inner e (u f) ∨ 0 < inner e (v f))

omit [Fintype I] [Fintype P] in
theorem mem_leaving {f : E} : f ∈ leaving e u v ι ↔
    f ∉ Set.range ι ∧ (0 < inner e (u f) ∨ 0 < inner e (v f)) := by
  classical
  simp [leaving]

omit [Fintype I] [Fintype P] in
theorem one_le_inner {x : I} (h : 0 < inner e x) : 1 ≤ inner e x := by
  classical
  obtain ⟨y, rfl⟩ := e.surjective x
  cases y with
  | inl k => rw [inner_inl]
  | inr p => simp [inner] at h

omit [Fintype I] [Fintype P] in
theorem card_leaving_le : ((leaving e u v ι).card : ℝ) ≤ ∑ k, load e u v (fun _ => 1) ι k := by
  classical
  rw [sum_load, leaving, Finset.card_filter]
  push_cast
  refine Finset.sum_le_sum fun f _ => ?_
  have h1 := inner_nonneg (e := e) (u f)
  have h2 := inner_nonneg (e := e) (v f)
  by_cases hf : f ∈ Set.range ι
  · simp [hf]
  · by_cases h3 : 0 < inner e (u f) ∨ 0 < inner e (v f)
    · rw [ite_eq_left ⟨hf, h3⟩, ite_eq_right hf, one_mul]
      rcases h3 with h3 | h3
      · linarith only [one_le_inner h3, h2]
      · linarith only [one_le_inner h3, h1]
    · rw [ite_eq_right fun h => h3 h.2, ite_eq_right hf, one_mul]
      exact add_nonneg h1 h2

omit [Fintype I] [Fintype P] [Fintype K] in
theorem load_mono {J' : E → ℝ} {c : ℝ} (h : ∀ f, J' f ≤ c) (k : K) :
    load e u v J' ι k ≤ c * load e u v (fun _ => 1) ι k := by
  classical
  rw [load, load, Finset.mul_sum]
  refine Finset.sum_le_sum fun f _ => ?_
  split_ifs <;> simp [h f]

omit [Fintype I] [Fintype P] in
theorem sum_load_one (hι : IsInside e u v u' v' ι) {c : ℝ}
    (hc : ∑ f, (inner e (u f) + inner e (v f)) = c) :
    ∑ k, load e u v (fun _ => 1) ι k = c - 2 * Fintype.card F := by
  classical
  have h1 : ∑ f, (if f ∈ Set.range ι then inner e (u f) + inner e (v f) else 0) =
      2 * Fintype.card F := by
    have hr : Finset.univ.filter (· ∈ Set.range ι) = Finset.univ.map ⟨ι, hι.inj⟩ := by
      ext x
      simp
    rw [← Finset.sum_filter, hr, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, hι.source, hι.target, inner_inl, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    ring
  rw [sum_load, ← hc, ← h1, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  split_ifs <;> ring

end Graph

variable {T : Type} [AddCommGroup T] [Fintype T] {p : Site →+ T} {L n : ℕ}

/-- The surface of the column. -/
theorem sum_load_split_le (hp : Set.InjOn p (box (n + L + 1) : Set Site)) :
    ∑ k, load (split hp) Prod.fst (FixedCenter.Large.target p) (fun _ => 1)
        (bondMap (L := L) (n := n) p) k ≤
      2 * (2 * L + 1)^2 + 4 * ((n:ℝ) + 1) * (2 * L + 1) := by
  classical
  have h1 : ∑ f : T × Fin 3, (inner (split hp) f.1 +
      inner (split hp) (FixedCenter.Large.target p f)) = 6 * Fintype.card (Cell L n) := by
    have h2 : ∑ f : T × Fin 3, inner (split hp) f.1 = 3 * Fintype.card (Cell L n) := by
      rw [Fintype.sum_prod_type, ← sum_inner (e := split hp), Finset.mul_sum]
      simp
    have h3 : ∑ f : T × Fin 3, inner (split hp) (FixedCenter.Large.target p f) =
        3 * Fintype.card (Cell L n) := by
      rw [Fintype.sum_prod_type_right]
      have h4 (d : Fin 3) : ∑ x : T, inner (split hp) (FixedCenter.Large.target p (x, d)) =
          Fintype.card (Cell L n) :=
        (Equiv.sum_comp (Equiv.addRight (p (Pi.single d 1))) fun x => inner (split hp) x).trans
          sum_inner
      simp [h4]
    rw [Finset.sum_add_distrib, h2, h3]
    ring
  rw [sum_load_one (isInside_split hp) h1]
  have h2 := FixedCenter.Large.Cylinder.rim_le (0 : Fin 3) L
  have h3 : (Fintype.card (Plate 0 L) : ℝ) = (2 * L + 1)^2 := by exact_mod_cast card_plate 0 L
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  push_cast
  rw [h3] at h2 ⊢
  have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * ((n:ℝ) + 1))
  linarith only [h4]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Deficit
end
