module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.SignForm
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Swap.Result

/-! The four-label law for windows on a finite graph, large-charge/labelexchange.md (1).
A table of windows is a finite sum of tables of sites, so a balanced table of nonzero
nonnegative windows is strictly positive on a graph in which all ordered pairs are joined. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Leg

open Product (table table_symm table_nonneg table_zero table_cross table_slide table_quad)
open Product.Swap (Law point point_nonneg siteTable siteTable_pos)

variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] {N : ℕ+} {i j : Fin N}
  {u v : E → I} {J : E → ℝ}

/-- A table on a graph as a linear function of one negative window. -/
def slot (u v : E → I) (J : E → ℝ) (i j : Fin N) (P M : Multiset (I → ℝ)) :
    (I → ℝ) →ₗ[ℝ] ℝ where
  toFun f := table u v J i j P (f ::ₘ M)
  map_add' := Graph.table_add P M
  map_smul' := Graph.table_smul P M

theorem negative_expand (P M : Multiset (I → ℝ)) (f : I → ℝ) :
    table u v J i j P (f ::ₘ M) = ∑ x, f x * table u v J i j P (point x ::ₘ M) := by
  have he : f = ∑ x, f x • point x := by
    funext y
    simp [point, Finset.sum_apply, Pi.single_apply]
  change slot u v J i j P M f = _
  conv_lhs => rw [he]
  simp only [map_sum, map_smul, smul_eq_mul]
  rfl

theorem positive_expand (P M : Multiset (I → ℝ)) (f : I → ℝ) :
    table u v J i j (f ::ₘ P) M = ∑ x, f x * table u v J i j (point x ::ₘ P) M := by
  rw [table_symm, negative_expand]
  exact Finset.sum_congr rfl fun x _ => by rw [table_symm]

section Positive

variable (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e)
include hij hJ

/-- Each window may be replaced by one of its sites, at the cost of a positive factor. -/
theorem exists_site (P : Multiset (I → ℝ)) (hP : ∀ f ∈ P, 0 ≤ f ∧ f ≠ 0) :
    ∃ S : Multiset I, S.card = P.card ∧ ∃ r : ℝ, 0 < r ∧ ∀ Q M : Multiset (I → ℝ),
      (∀ f ∈ Q, 0 ≤ f) → (∀ f ∈ M, 0 ≤ f) →
      r * table u v J i j (S.map point + Q) M ≤ table u v J i j (P + Q) M := by
  induction P using Multiset.induction_on with
  | empty => exact ⟨0, rfl, 1, one_pos, fun Q M _ _ => by simp⟩
  | cons f P ih =>
    obtain ⟨S, hS, r, hr, h⟩ := ih fun g hg => hP g (Multiset.mem_cons_of_mem hg)
    obtain ⟨hf, hn⟩ := hP f (Multiset.mem_cons_self _ _)
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hn
    have hp : 0 < f x := (hf x).lt_of_ne' hx
    refine ⟨x ::ₘ S, by simp [hS], r * f x, mul_pos hr hp, fun Q M hQ hM => ?_⟩
    have hs : ∀ g ∈ S.map point + Q, 0 ≤ g := fun g hg => by
      rcases Multiset.mem_add.mp hg with hg | hg
      · exact Product.Swap.forall_point S g hg
      · exact hQ g hg
    have h₁ := Finset.single_le_sum (f := fun y => f y *
      table u v J i j (point y ::ₘ (S.map point + Q)) M) (fun y _ => mul_nonneg (hf y)
        (table_nonneg hij hJ (Multiset.forall_mem_cons.mpr ⟨point_nonneg y, hs⟩) hM))
      (Finset.mem_univ x)
    rw [← positive_expand] at h₁
    have h₂ := h (f ::ₘ Q) M (Multiset.forall_mem_cons.mpr ⟨hf, hQ⟩) hM
    rw [Multiset.add_cons, Multiset.add_cons] at h₂
    rw [Multiset.map_cons, Multiset.cons_add, Multiset.cons_add, mul_assoc]
    exact (mul_le_mul_of_nonneg_left h₁ hr.le).trans h₂

/-- Every balanced table of nonzero nonnegative windows is strictly positive. -/
theorem table_pos (full : ∀ x y, ∃ e, u e = x ∧ v e = y ∧ 0 < J e) {P M : Multiset (I → ℝ)}
    (hP : ∀ f ∈ P, 0 ≤ f ∧ f ≠ 0) (hM : ∀ f ∈ M, 0 ≤ f ∧ f ≠ 0) (h : P.card = M.card) :
    0 < table u v J i j P M := by
  obtain ⟨S, hS, r, hr, h₁⟩ := exists_site (u := u) (v := v) hij hJ P hP
  obtain ⟨K, hK, s, hs, h₂⟩ := exists_site (u := u) (v := v) hij hJ M hM
  have h₃ := h₁ 0 M (by simp) fun f hf => (hM f hf).1
  have h₄ := h₂ 0 (S.map point) (by simp) (Product.Swap.forall_point S)
  simp only [add_zero] at h₃ h₄
  rw [table_symm u v J i j (K.map point), table_symm u v J i j M] at h₄
  have hp : 0 < table u v J i j (S.map point) (K.map point) :=
    siteTable_pos hij hJ full (by omega)
  exact (mul_pos hr ((mul_pos hs hp).trans_le h₄)).trans_le h₃

/-- The tables of nonzero nonnegative windows on a graph in which all ordered pairs are
joined satisfy the law. -/
theorem window_law (full : ∀ x y, ∃ e, u e = x ∧ v e = y ∧ 0 < J e) {Λ : Type*}
    {φ : Λ → I → ℝ} (h₀ : ∀ a, 0 ≤ φ a) (h₁ : ∀ a, φ a ≠ 0) :
    Law fun P M : Multiset Λ => table u v J i j (P.map φ) (M.map φ) := by
  have hn (P : Multiset Λ) : ∀ f ∈ P.map φ, 0 ≤ f := fun f hf => by
    obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hf
    exact h₀ a
  have hp (P : Multiset Λ) : ∀ f ∈ P.map φ, 0 ≤ f ∧ f ≠ 0 := fun f hf => by
    obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hf
    exact ⟨h₀ a, h₁ a⟩
  have hI (a : Λ) : Nonempty I := ⟨(Function.ne_iff.mp (h₁ a)).choose⟩
  exact {
    symm := fun P M => table_symm u v J i j _ _
    nonneg := fun P M => table_nonneg hij hJ (hn P) (hn M)
    zero := fun P M h => table_zero hij (by simpa only [Multiset.card_map] using h)
    pos := fun P M h => table_pos hij hJ full (hp P) (hp M)
      (by simpa only [Multiset.card_map] using h)
    cross := fun P M a b c d => by
      have := hI a
      simpa only [Multiset.map_cons] using (table_cross (u := u) (v := v) hij hJ
        (h₀ a) (h₀ b) (h₀ c) (h₀ d) (hn P) (hn M)).1
    uncross := fun P M a b c d => by
      have := hI a
      simpa only [Multiset.map_cons] using (table_cross (u := u) (v := v) hij hJ
        (h₀ a) (h₀ b) (h₀ c) (h₀ d) (hn P) (hn M)).2
    slide := fun P M a b c d => by
      have := hI a
      simpa only [Multiset.map_cons] using table_slide (u := u) (v := v) hij hJ
        (h₀ a) (h₀ b) (h₀ c) (h₀ d) (hn P) (hn M)
    quad := fun P M a b c d => by
      have := hI a
      simpa only [Multiset.map_cons] using table_quad (u := u) (v := v) hij hJ
        (h₀ a) (h₀ b) (h₀ d) (hn P) (hn M) (h₀ c) }

end Positive

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Leg
end
