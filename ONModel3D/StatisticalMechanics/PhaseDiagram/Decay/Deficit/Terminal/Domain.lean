module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition.Third
public import Mathlib.Data.Fintype.Pi

/-! Square sums on finite sets which may differ from slot to slot. This allows an
ordinary site to serve also as an exceptional site in a different slot. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal

open Finset Table.Partition

variable {V J I : Type} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]

theorem domain_sum {B : J → Type} (S : ∀ j, Finset (B j)) (f : (∀ j, B j) → ℝ) :
    ∑ x ∈ Fintype.piFinset S, f x = ∑ x : ∀ i, ↥(S i), f (fun i => (x i).val) := by
  refine sum_bij' (fun x hx i => ⟨x i,Fintype.mem_piFinset.mp hx i⟩)
    (fun y _ i => (y i).val) (fun _ _ => mem_univ _)
    (fun y _ => Fintype.mem_piFinset.mpr fun i => (y i).property)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

/-- Square norm on a rectangle. -/
def rect (S : J → Finset V) (f : (J → V) → ℝ) : ℝ :=
  Real.sqrt (∑ x ∈ Fintype.piFinset S, f x ^ 2)

theorem rect_size (S : J → Finset V) (f : (J → V) → ℝ) :
    rect S f = size (fun x : ∀ i, ↥(S i) => f (fun i => (x i).val)) :=
  congrArg Real.sqrt (domain_sum S fun x => f x ^ 2)

theorem rect_const (S : Finset V) (f : (J → V) → ℝ) :
    rect (fun _ => S) f = Tensor.square (fun x : J → ↥S => f (fun i => (x i).val)) :=
  rect_size _ _

theorem rect_equiv (e : I ≃ J) {S : J → Finset V} {T : I → Finset V}
    {f : (J → V) → ℝ} {g : (I → V) → ℝ} (h : ∀ i, S (e i) = T i)
    (he : ∀ x, f x = g (x ∘ e)) : rect S f = rect T g := by
  refine congrArg Real.sqrt (sum_equiv (e.symm.arrowCongr (Equiv.refl V)) (fun x => ?_)
    (fun x _ => congrArg (· ^ 2) (he x)))
  simp only [Fintype.mem_piFinset,Equiv.arrowCongr_apply,Equiv.symm_symm,← h]
  exact e.forall_congr_right.symm

theorem rect_triangle {α : Type} (s : Finset α) (S : J → Finset V)
    (f : α → (J → V) → ℝ) :
    rect S (fun x => ∑ i ∈ s, f i x) ≤ ∑ i ∈ s, rect S (f i) := by
  simp_rw [rect_size]
  exact size_sum s fun i (x : ∀ j, ↥(S j)) => f i fun j => (x j).val

theorem rect_tensor {B : I → Type} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
    (e : (Σ i, B i) ≃ J) (S : J → Finset V) (f : ∀ i, (B i → V) → ℝ) :
    rect S (fun x => ∏ i, f i fun b => x (e ⟨i,b⟩)) =
      ∏ i, rect (fun b => S (e ⟨i,b⟩)) (f i) := by
  let W := fun i => Fintype.piFinset fun b => S (e ⟨i,b⟩)
  have hs (x : J → V) : x ∈ Fintype.piFinset S ↔ (sort e x) ∈ Fintype.piFinset W := by
    simp only [W,Fintype.mem_piFinset]
    exact ⟨fun h i b => h _,fun h j => by obtain ⟨⟨i,b⟩,rfl⟩ := e.surjective j; exact h i b⟩
  have h : (∑ x ∈ Fintype.piFinset S, (∏ i, f i fun b => x (e ⟨i,b⟩)) ^ 2) =
      ∑ y ∈ Fintype.piFinset W, (∏ i, f i (y i)) ^ 2 :=
    sum_equiv (sort e) hs (fun _ _ => rfl)
  rw [rect,h,domain_sum W]
  refine (size_pi (fun i (x : ↥(W i)) => f i x.val)).trans ?_
  refine prod_congr rfl fun i _ => ?_
  exact congrArg Real.sqrt (sum_coe_sort (W i) fun x => f i x ^ 2)

omit [Fintype J] in
def amount (S : J → Finset V) (K : Family J V) : Series J ℝ :=
  fun A => rect (fun i : ↥A => S i) (K A)

omit [Fintype J] in
theorem amount_nonneg (S : J → Finset V) (K : Family J V) (A : Finset J) :
    0 ≤ amount S K A := Real.sqrt_nonneg _

omit [Fintype J] in
theorem amount_exp (S : J → Finset V) (K : Family J V) (A : Finset J) :
    amount S K.exp A ≤ expo (amount S K) A := by
  change rect (fun i : ↥A => S i) (fun x => expo (K.at x) A) ≤ _
  simp_rw [K.expo_at]
  refine (rect_triangle _ _ _).trans (le_of_eq ?_)
  refine sum_congr rfl fun π _ => ?_
  rw [← prod_coe_sort π.parts (fun B => amount S K B)]
  exact rect_tensor π.equivSigmaParts.symm (fun i : ↥A => S i)
    (fun B : ↥π.parts => K B.val)

omit [Fintype J] in
theorem amount_mul (S : J → Finset V) (K G : Family J V) (A : Finset J) :
    amount S (K.mul G) A ≤ (amount S K * amount S G) A := by
  have e : (K.mul G) A = fun x => ∑ B ∈ A.powerset.attach,
      K B.1 (fun i => x ⟨i, mem_powerset.1 B.2 i.2⟩) * G (A \ B.1) fun i => x ⟨i, sdiff_subset i.2⟩ := by
    ext x
    rw [Family.mul, Series.mul_apply, ← sum_attach]
    exact sum_congr rfl fun B _ => by
      rw [Family.at_apply _ _ (mem_powerset.1 B.2), Family.at_apply _ _ sdiff_subset]
  rw [amount,e,Series.mul_apply,← sum_attach]
  refine (rect_triangle _ _ _).trans (le_of_eq (sum_congr rfl fun B _ => ?_))
  have he := rect_tensor (V := V) (Family.cleave (mem_powerset.mp B.2)) (fun i : ↥A => S i)
    fun b => Bool.rec (G (A \ B.1)) (K B.1) b
  simp only [Fintype.prod_bool] at he
  exact he

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal
end
