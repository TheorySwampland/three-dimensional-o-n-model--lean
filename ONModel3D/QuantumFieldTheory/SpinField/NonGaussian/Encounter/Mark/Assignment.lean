module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Mark.Law

/-! A prescribed ordered tuple of marked positions. Marginalize
every unobserved site in the original product law, then sum over
the choices in either of the two possible orders. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Mark

open Trail
open scoped Classical

variable {I : Type} {m : ℕ}

def assigned (X : Fin m → I) (p r : Fin m → ℕ) (q : I → Choice) : ℝ :=
  ∏ i, if q (X i) = some (p i,r i) then (1:ℝ) else 0

theorem assigned_nonneg (X : Fin m → I) (p r : Fin m → ℕ) (q : I → Choice) :
    0 ≤ assigned X p r q :=
  Finset.prod_nonneg fun _ _ => by split <;> norm_num

theorem assigned_one {X : Fin m → I} {p r : Fin m → ℕ} {q : I → Choice}
    (h : ∀ i, q (X i) = some (p i,r i)) : assigned X p r q = 1 := by
  simp only [assigned,h,ite_true,Finset.prod_const_one]

variable [DecidableEq I] [Fintype I] {X : Fin m → I} {n : I → ℕ} {t u : List I}

theorem average_assigned (n : I → ℕ) (t u : List I) (hx : Function.Injective X)
    (p r : Fin m → ℕ) :
    average n t u (assigned X p r) ≤ ∏ i, chance (n (X i)) := by
  let g := Function.extend X (fun i => (p i,r i)) (fun _ => (0,0))
  let F (x : I) (z : Choice) : ℝ := if z = some (g x) then 1 else 0
  have he : assigned X p r = fun q =>
      ∏ x ∈ Finset.univ.image X, F x (q x) := by
    funext q
    rw [Finset.prod_image hx.injOn]
    simp only [assigned,F,g,hx.extend_apply]
  rw [he,average_product,Finset.prod_image hx.injOn]
  apply Finset.prod_le_prod₀
  · intro i _
    simp only [F,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq']
    split
    · exact chance_nonneg _
    · exact le_rfl
  · intro i _
    simp only [F,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq']
    split
    · exact le_rfl
    · exact chance_nonneg _

def selections (X : Fin m → I) (t u : List I) (Y : Fin m → I) (π : Fin m → Fin m)
    (q : I → Choice) : ℝ :=
  ∑ p ∈ ordered X t, ∑ r ∈ ordered Y u, assigned X p (r ∘ π) q

omit [Fintype I] in
theorem selections_nonneg (X : Fin m → I) (t u : List I) (Y : Fin m → I)
    (π : Fin m → Fin m) (q : I → Choice) : 0 ≤ selections X t u Y π q :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => assigned_nonneg _ _ _ _

omit [Fintype I] in
theorem selections_one {q : I → Choice} {Y : Fin m → I} {π : Fin m → Fin m}
    {p r : Fin m → ℕ} (hp : p ∈ ordered X t) (hr : r ∈ ordered Y u)
    (h : ∀ i, q (X i) = some (p i,r (π i))) :
    1 ≤ selections X t u Y π q := by
  unfold selections
  refine le_trans ?_ (Finset.single_le_sum (f := fun j => ∑ k ∈ ordered Y u,
    assigned X j (k ∘ π) q) (fun _ _ => Finset.sum_nonneg fun _ _ =>
      assigned_nonneg _ _ _ _) hp)
  exact (assigned_one (X := X) (p := p) (r := r ∘ π) h).symm.trans_le
    (Finset.single_le_sum (f := fun k => assigned X p (k ∘ π) q)
      (fun _ _ => assigned_nonneg _ _ _ _) hr)

theorem average_selections (n : I → ℕ) (t u : List I) (hx : Function.Injective X)
    (Y : Fin m → I) (π : Fin m → Fin m) {b : ℝ}
    (hb : ((ordered Y u).card : ℝ) ≤ b) :
    average n t u (selections X t u Y π) ≤
      (∏ i, chance (n (X i))) * (ways (List.ofFn X) t * b) := by
  have hn : 0 ≤ ∏ i, chance (n (X i)) := Finset.prod_nonneg fun _ _ => chance_nonneg _
  unfold selections
  simp_rw [average_sum]
  refine (Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun r _ =>
    average_assigned n t u hx p (r ∘ π)).trans ?_
  rw [Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul]
  have hg := mul_le_mul (ordered_bound X t) hb (Nat.cast_nonneg _) (ways_nonneg _ _)
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hg hn)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Mark
end
