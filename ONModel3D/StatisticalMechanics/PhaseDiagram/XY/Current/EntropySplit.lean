module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Law
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! Split the bonds of a finite graph into two parts. Fixing the first
current inserts its charge in the second part. In the partition function
one can retain just the terms balanced separately in both parts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current

variable {I B C E : Type}

def splitArrow (e : B ⊕ C ≃ E) : Arrow B ⊕ Arrow C ≃ Arrow E :=
  (Equiv.sumProdDistrib B C Bool).symm.trans (e.prodCongr (Equiv.refl Bool))

/-- Restrict the arrow counts to the two parts of a bond partition. -/
def splitCounts (e : B ⊕ C ≃ E) :
    (Arrow E → ℕ) ≃ ((Arrow B → ℕ) × (Arrow C → ℕ)) :=
  (Equiv.arrowCongr (splitArrow e).symm (Equiv.refl ℕ)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

theorem splitCounts_fst (e : B ⊕ C ≃ E) (m : Arrow E → ℕ) :
    (splitCounts e m).1 = fun a => m (e (.inl a.1),a.2) := rfl

theorem splitCounts_snd (e : B ⊕ C ≃ E) (m : Arrow E → ℕ) :
    (splitCounts e m).2 = fun a => m (e (.inr a.1),a.2) := rfl

variable [Fintype B] [Fintype C] [Fintype E]

theorem weight_split (e : B ⊕ C ≃ E) (A : E → ℝ) (m : Arrow E → ℕ) :
    weight (rate A) m = weight (rate (A ∘ e ∘ Sum.inl)) (splitCounts e m).1 *
      weight (rate (A ∘ e ∘ Sum.inr)) (splitCounts e m).2 :=
  ((splitArrow e).prod_comp (fun a => rate A a ^ m a / (m a).factorial)).symm.trans
    (Fintype.prod_sum_type _)

theorem monomial_split (e : B ⊕ C ≃ E) (q : E → Charge I) (m : Arrow E → ℕ) :
    monomial (direction q) m =
      monomial (direction (q ∘ e ∘ Sum.inl)) (splitCounts e m).1 *
        monomial (direction (q ∘ e ∘ Sum.inr)) (splitCounts e m).2 :=
  ((splitArrow e).prod_comp (fun a => direction q a ^ m a)).symm.trans
    (Fintype.prod_sum_type _)

theorem sector_split (e : B ⊕ C ≃ E) (q : E → Charge I) (A : E → ℝ) (p : Charge I)
    (u : (Arrow B → ℕ) × (Arrow C → ℕ)) :
    sector (direction q) (rate A) p ((splitCounts e).symm u) =
      weight (rate (A ∘ e ∘ Sum.inl)) u.1 *
        sector (direction (q ∘ e ∘ Sum.inr)) (rate (A ∘ e ∘ Sum.inr))
          (p * monomial (direction (q ∘ e ∘ Sum.inl)) u.1) u.2 := by
  rw [sector,weight_split e,monomial_split e,Equiv.apply_symm_apply,← mul_assoc,
    sector,mul_ite,mul_zero]

variable {A : E → ℝ}

theorem sector_product_le (e : B ⊕ C ≃ E) (q : E → Charge I) (ha : ∀ i, 0 ≤ A i)
    (u : (Arrow B → ℕ) × (Arrow C → ℕ)) :
    sector (direction (q ∘ e ∘ Sum.inl)) (rate (A ∘ e ∘ Sum.inl)) 1 u.1 *
        sector (direction (q ∘ e ∘ Sum.inr)) (rate (A ∘ e ∘ Sum.inr)) 1 u.2 ≤
      sector (direction q) (rate A) 1 ((splitCounts e).symm u) := by
  rw [sector_split,one_mul]
  by_cases h : monomial (direction (q ∘ e ∘ Sum.inl)) u.1 = 1
  · rw [h]
    simp [sector,h]
  · have hz : sector (direction (q ∘ e ∘ Sum.inl)) (rate (A ∘ e ∘ Sum.inl)) 1 u.1 = 0 := by
      simp [sector,h]
    rw [hz,zero_mul]
    exact mul_nonneg (weight_nonneg (rate_nonneg fun i => ha (e (.inl i))) _)
      (sector_nonneg _ (rate_nonneg fun i => ha (e (.inr i))) _ _)

/-- No disjointness of vertex sets is assumed. Each pair of separately
balanced currents contributes to the full zero-charge sum. -/
theorem partition_product_le [Fintype I] (e : B ⊕ C ≃ E) (q : E → Charge I)
    (ha : ∀ i, 0 ≤ A i) :
    partition (q ∘ e ∘ Sum.inl) (A ∘ e ∘ Sum.inl) 1 *
        partition (q ∘ e ∘ Sum.inr) (A ∘ e ∘ Sum.inr) 1 ≤ partition q A 1 := by
  have hi := hasSum_partition (q ∘ e ∘ Sum.inl) (A ∘ e ∘ Sum.inl)
  have ho := hasSum_partition (q ∘ e ∘ Sum.inr) (A ∘ e ∘ Sum.inr)
  have hp := hi.mul ho (hi.summable.mul_of_nonneg ho.summable
    (sector_nonneg _ (rate_nonneg fun i => ha (e (.inl i))) _)
    (sector_nonneg _ (rate_nonneg fun i => ha (e (.inr i))) _))
  exact hasSum_le (sector_product_le e q ha) hp
    ((splitCounts e).symm.hasSum_iff.mpr (hasSum_partition q A))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current
end
