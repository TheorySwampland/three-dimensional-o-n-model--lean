module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition.Matrix
public import Mathlib.Data.Fintype.Option
public import Mathlib.Logic.Equiv.Option
public import Mathlib.Algebra.BigOperators.Option
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators

/-! Norms of the tensor product of finitely many tables with disjoint slots, for
any distribution of the slots to the factors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition

open Finset

variable {α β : Type} [Fintype α] [Fintype β]

theorem Bound.equiv {α' β' : Type} [Fintype α'] [Fintype β'] {M : α → β → ℝ} {c : ℝ}
    (h : Bound M c) (e : α' ≃ α) (f : β' ≃ β) : Bound (fun p q => M (e p) (f q)) c := by
  refine ⟨h.1, fun u v => ?_⟩
  have := h.2 (fun p => u (e.symm p)) fun q => v (f.symm q)
  rw [size_equiv e.symm u, size_equiv f.symm v, ← Equiv.sum_comp e] at this
  simp only [Equiv.symm_apply_apply] at this
  rw [sum_congr rfl fun p _ => (Equiv.sum_comp f _).symm] at this
  simpa only [Equiv.symm_apply_apply] using this

theorem bound_one [Unique α] [Unique β] : Bound (fun (_ : α) (_ : β) => 1) 1 := by
  refine ⟨zero_le_one, fun u v => ?_⟩
  simp [size, Real.sqrt_sq_eq_abs, abs_mul]

/-- The tensor product of finitely many bounded matrices. -/
theorem bound_pi {A : Type} [Fintype A] [DecidableEq A] {α β : A → Type} [∀ a, Fintype (α a)]
    [∀ a, Fintype (β a)] {M : ∀ a, α a → β a → ℝ} {c : A → ℝ} (h : ∀ a, Bound (M a) (c a)) :
    Bound (fun (p : ∀ a, α a) (q : ∀ a, β a) => ∏ a, M a (p a) (q a)) (∏ a, c a) := by
  let P (A : Type) [Fintype A] : Prop := ∀ [DecidableEq A] (α β : A → Type)
    [∀ a, Fintype (α a)] [∀ a, Fintype (β a)] (M : ∀ a, α a → β a → ℝ) (c : A → ℝ),
    (∀ a, Bound (M a) (c a)) →
    Bound (fun (p : ∀ a, α a) (q : ∀ a, β a) => ∏ a, M a (p a) (q a)) (∏ a, c a)
  suffices k : P A from k α β M c h
  refine Fintype.induction_empty_option (P := P) ?_ ?_ ?_ A
  · intro A B _ e hA _ α β _ _ M c h
    classical
    let := Fintype.ofEquiv B e.symm
    have k := hA (fun a => α (e a)) (fun a => β (e a)) (fun a => M (e a)) (fun a => c (e a))
      fun a => h (e a)
    have k := k.equiv (Equiv.piCongrLeft α e).symm (Equiv.piCongrLeft β e).symm
    rw [Equiv.prod_comp e c] at k
    convert k using 3 with p q
    exact (Equiv.prod_comp e fun a => M a (p a) (q a)).symm
  · intro _ α β _ _ M c h
    simpa using bound_one (α := ∀ a, α a) (β := ∀ a, β a)
  · intro A _ hA _ α β _ _ M c h
    classical
    have k := (h none).prod (hA (fun a => α (some a)) (fun a => β (some a)) (fun a => M (some a))
      (fun a => c (some a)) fun a => h (some a))
    have k := k.equiv (Equiv.piOptionEquivProd (β := α)) (Equiv.piOptionEquivProd (β := β))
    rw [Fintype.prod_option]
    convert k using 3 with p q
    exact Fintype.prod_option _

theorem size_pi {A : Type} [Fintype A] [DecidableEq A] {α : A → Type} [∀ a, Fintype (α a)]
    (u : ∀ a, α a → ℝ) : size (fun p : ∀ a, α a => ∏ a, u a (p a)) = ∏ a, size (u a) := by
  refine (sq_eq_sq₀ (size_nonneg _) (prod_nonneg fun _ _ => size_nonneg _)).1 ?_
  simp only [size_sq, ← prod_pow]
  exact (Fintype.prod_sum fun a p => u a p ^ 2).symm

variable {A J V : Type} {I : A → Type}

/-- The sites of a table sorted by the factors. -/
def sort (e : (Σ a, I a) ≃ J) : (J → V) ≃ ∀ a, I a → V where
  toFun x a i := x (e ⟨a, i⟩)
  invFun p j := p (e.symm j).1 (e.symm j).2
  left_inv x := by ext j; simp
  right_inv p := by
    ext a i
    have (z : Σ a, I a) (h : z = ⟨a, i⟩) : p z.1 z.2 = p a i := by subst h; rfl
    exact this _ (e.symm_apply_apply _)

variable [Fintype A] [DecidableEq A] [Fintype V] [Fintype J] [DecidableEq J]
  [∀ a, Fintype (I a)] [∀ a, DecidableEq (I a)]

/-- The square norm of a tensor product. -/
theorem size_tensor (e : (Σ a, I a) ≃ J) (K : ∀ a, (I a → V) → ℝ) :
    size (fun x : J → V => ∏ a, K a fun i => x (e ⟨a, i⟩)) = ∏ a, size (K a) := by
  rw [← size_pi, ← size_equiv (sort e)]
  rfl

/-- A table as a matrix, the rows are the slots with the property `s`. -/
def bend (s : J → Prop) [DecidablePred s] (T : (J → V) → ℝ) (p : {j // s j} → V)
    (q : {j // ¬ s j} → V) : ℝ :=
  T fun j => if h : s j then p ⟨j, h⟩ else q ⟨j, h⟩

/-- The sites on the slots with a property sorted by the factors. -/
def sortOn (e : (Σ a, I a) ≃ J) (s : J → Prop) :
    ({j // s j} → V) ≃ ∀ a, {i : I a // s (e ⟨a, i⟩)} → V where
  toFun x a i := x ⟨e ⟨a, i.1⟩, i.2⟩
  invFun p j := p (e.symm j).1 ⟨(e.symm j).2, by simpa using j.2⟩
  left_inv x := by ext j; simp
  right_inv p := by
    ext a i
    have (z : Σ a, I a) (h : z = ⟨a, i.1⟩) (k : s (e z)) : p z.1 ⟨z.2, k⟩ = p a i := by
      subst h; rfl
    exact this _ (e.symm_apply_apply _) _

/-- The operator norm of a tensor product. -/
theorem bound_tensor (e : (Σ a, I a) ≃ J) (s : J → Prop) [DecidablePred s]
    {K : ∀ a, (I a → V) → ℝ} {c : A → ℝ}
    (h : ∀ a, Bound (bend (fun i => s (e ⟨a, i⟩)) (K a)) (c a)) :
    Bound (bend s fun x : J → V => ∏ a, K a fun i => x (e ⟨a, i⟩)) (∏ a, c a) := by
  exact (bound_pi h).equiv (sortOn e s) (sortOn e fun j => ¬ s j)

theorem Bound.add {M M' : α → β → ℝ} {c c' : ℝ} (h : Bound M c) (h' : Bound M' c') :
    Bound (fun p q => M p q + M' p q) (c + c') := by
  refine ⟨add_nonneg h.1 h'.1, fun u v => ?_⟩
  simp only [add_mul, sum_add_distrib]
  exact (abs_add_le _ _).trans (add_le_add (h.2 u v) (h'.2 u v))

theorem bound_zero : Bound (fun (_ : α) (_ : β) => 0) 0 :=
  ⟨le_rfl, fun u v => by simp⟩

theorem bound_sum {S : Type} (s : Finset S) {M : S → α → β → ℝ} {c : S → ℝ}
    (h : ∀ i ∈ s, Bound (M i) (c i)) :
    Bound (fun p q => ∑ i ∈ s, M i p q) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bound_zero
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self i s)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Bound.mono {M : α → β → ℝ} {c c' : ℝ} (h : Bound M c) (hc : c ≤ c') : Bound M c' :=
  ⟨h.1.trans hc, fun u v => (h.2 u v).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (size_nonneg u)) (size_nonneg v))⟩

theorem size_add (u v : α → ℝ) : size (fun p => u p + v p) ≤ size u + size v := by
  refine abs_le_of_sq_le_sq' ?_ (add_nonneg (size_nonneg u) (size_nonneg v)) |>.2
  have h := (le_abs_self _).trans (abs_sum_le u v)
  rw [add_sq, size_sq, size_sq, size_sq]
  simp only [add_sq, sum_add_distrib]
  rw [show ∑ p, 2 * u p * v p = 2 * ∑ p, u p * v p from by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring]
  linarith

theorem size_sum {S : Type} (s : Finset S) (u : S → α → ℝ) :
    size (fun p => ∑ i ∈ s, u i p) ≤ ∑ i ∈ s, size (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [size]
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (size_add _ _).trans (by gcongr)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition
end
