module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Domain

/-! Growth estimates for products and small exponential factors on rectangles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal

open Finset Table.Partition

variable {V J : Type} [DecidableEq J] {S : J → Finset V}
  {K G : Family J V} {w w' : J → ℝ} {a a' : ℝ}

/-- A prefactor and an independent factor for each slot. -/
def Product (S : J → Finset V) (K : Family J V) (a : ℝ) (w : J → ℝ) : Prop :=
  ∀ A, amount S K A ≤ a * ∏ i ∈ A, w i

theorem Product.mono (h : Product S K a w) (ha : 0 ≤ a) (hw : ∀ i, 0 ≤ w i)
    (h' : ∀ i, w i ≤ w' i) : Product S K a w' := fun A =>
  (h A).trans (mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun i _ => hw i) fun i _ => h' i) ha)

theorem Product.mul (h : Product S K a w) (h' : Product S G a' w) :
    Product S (K.mul G) (a*a') (fun i => 2 * w i) := by
  intro A
  refine (amount_mul S K G A).trans ?_
  rw [Series.mul_apply]
  have h₁ (B) (hB : B ∈ A.powerset) :
      amount S K B * amount S G (A \ B) ≤ a*a' * ∏ i ∈ A, w i := by
    refine (mul_le_mul (h B) (h' _) (amount_nonneg _ _ _)
      ((amount_nonneg _ _ _).trans (h B))).trans_eq ?_
    rw [← prod_sdiff (mem_powerset.mp hB)]
    ring
  refine (sum_le_sum h₁).trans_eq ?_
  rw [sum_const,card_powerset,nsmul_eq_mul,prod_mul_distrib,prod_const]
  push_cast
  ring

theorem product_exp {n : ℝ} (hn : 0 < n) (hw : ∀ i, 0 ≤ w i)
    (hc : ∀ A : Finset J, (#A:ℝ) ≤ n)
    (h : ∀ A, A.Nonempty → amount S K A ≤ ∏ i ∈ A, w i / n) :
    Product S K.exp 1 w := by
  intro A
  refine (amount_exp S K A).trans ((expo_le (w := fun i => w i / n)
    (fun B _ hB => ⟨amount_nonneg S K B,h B hB⟩)).trans ?_)
  rw [prod_div_distrib,prod_const,← mul_div_assoc,div_le_iff₀ (by positivity),one_mul,mul_comm _ (n^_)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (hc A) _)
    (prod_nonneg fun i _ => hw i)

theorem amount_zero {A : Finset J} (h : ∀ x, K A x = 0) : amount S K A = 0 := by
  simp [amount,rect,h]

theorem amount_one {A : Finset J} (h : A = ∅) : amount S K.exp A = 1 := by
  subst A
  let : IsEmpty ↥(∅ : Finset J) := ⟨fun i => notMem_empty _ i.property⟩
  rw [amount,rect_size]
  simp [Family.exp,expo_empty,size]

/-- If every block in the exponent is supported on unmarked slots, this is also true of
the exponential. -/
theorem exp_zero {tag : J → Prop} (h : ∀ A : Finset J, (∃ a ∈ A, tag a) → ∀ x, K A x = 0)
    {A : Finset J} (ha : ∃ a ∈ A, tag a) : ∀ x, K.exp A x = 0 := by
  obtain ⟨a,ha,ht⟩ := ha
  intro x
  refine sum_eq_zero fun π _ => ?_
  obtain ⟨B,hB,hb⟩ := π.exists_mem ha
  refine prod_eq_zero hB ?_
  rw [Family.at_apply _ _ (π.subset hB),h B ⟨a,hb,ht⟩]

/-- Product of four families, with the same factors in every slot. -/
theorem Product.mul_four {H U : Family J V} (h : Product S K a w)
    (hG : Product S G 1 w) (hH : Product S H 1 w) (hU : Product S U 1 w)
    (hw : ∀ i, 0 ≤ w i) (ha : 0 ≤ a) :
    Product S (K.mul (G.mul (H.mul U))) a (fun i => 8 * w i) := by
  have h₁ := hH.mul hU
  have h₂ := (hG.mono zero_le_one hw (fun i => by linarith [hw i] : ∀ i, w i ≤ 2 * w i)).mul h₁
  have h₃ := (h.mono ha hw (fun i => by linarith [hw i] : ∀ i, w i ≤ 2 * (2 * w i))).mul h₂
  simpa only [one_mul,mul_one,show (fun i => 2 * (2 * (2 * w i))) = fun i => 8 * w i
    from funext fun i => by ring] using h₃

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal
end
