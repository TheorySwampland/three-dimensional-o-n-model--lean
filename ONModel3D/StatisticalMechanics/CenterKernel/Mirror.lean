module

public import ONModel3D.StatisticalMechanics.CenterKernel.Window
public import ONModel3D.StatisticalMechanics.Prism.Ends
public import ONModel3D.StatisticalMechanics.Prism.Reversible

/-! Reflection at height zero for the first column and at height one half
for the extended column, center-plane/record.md, lines 70–79, and
center-kernel/durable.md, lines 3–30. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterKernel

open MeasureTheory LayerChain Prism

variable {N : ℕ+} {β : ℝ} {S : Finset Site}

private theorem integral_pair_swap (hβ : 0 ≤ β) {k : Fin 3} {L : ℕ} (hS : S ⊆ face k L)
    (t : ℤ) (m n : ℕ) (F G : C(Pattern N S,ℝ)) (ω : SpinConfiguration N) :
    (∫ σ, pair k (t+m) F G σ ∂(volumeLaw β (column k (face k L) t (m+1+n)) 0 ω).toMeasure) =
      ∫ σ, pair k (t+n) G F σ ∂(volumeLaw β (column k (face k L) t (n+1+m)) 0 ω).toMeasure := by
  have he (i j : ℕ) (f g : C(Pattern N S,ℝ)) :=
    edge_eq_volume hβ (face_flat k L) t i j ω (pairTest hS f g)
  simp only [pairTest_apply] at he
  refine (he m n F G).trans (((spin N (face k L) hβ).edge_swap m n (pairTest hS F G)).trans
    (Eq.trans ?_ (he n m G F).symm))
  exact integral_congr_ae (ae_of_all _ fun z => mul_comm _ _)

theorem integral_first_swap (hβ : 0 ≤ β) {k : Fin 3} {L : ℕ} (hL : 1 ≤ L)
    (hS : S ⊆ face k L) (F G : C(Pattern N S,ℝ)) (ω : SpinConfiguration N) :
    (∫ σ, pair k (-1) F G σ ∂(volumeLaw β (first k L) 0 ω).toMeasure) =
      ∫ σ, pair k 0 G F σ ∂(volumeLaw β (first k L) 0 ω).toMeasure := by
  have he := integral_pair_swap hβ hS (-L) (L-1) L F G ω
  rw [first, slab, ite_eq_left (by omega)]
  rwa [show -(L:ℤ) + (↑(L-1:ℕ):ℤ) = -1 by omega, neg_add_cancel,
    show L-1+1+L = ((L:ℤ) - -L).toNat by omega,
    show L+1+(L-1) = ((L:ℤ) - -L).toNat by omega] at he

theorem integral_one_swap (hβ : 0 ≤ β) {k : Fin 3} {L : ℕ} (hL : 1 ≤ L)
    (hS : S ⊆ face k L) (F G : C(Pattern N S,ℝ)) (ω : SpinConfiguration N) :
    (∫ σ, pair k 0 F G σ ∂(volumeLaw β (other k L .one) 0 ω).toMeasure) =
      ∫ σ, pair k 0 G F σ ∂(volumeLaw β (other k L .one) 0 ω).toMeasure := by
  have he := integral_pair_swap hβ hS (-L) L L F G ω
  change (∫ σ, pair k 0 F G σ ∂(volumeLaw β (slab k L (-L) (L+1)) 0 ω).toMeasure) =
    ∫ σ, pair k 0 G F σ ∂(volumeLaw β (slab k L (-L) (L+1)) 0 ω).toMeasure
  rw [slab, ite_eq_left (by omega)]
  rwa [neg_add_cancel, show L+1+L = ((L:ℤ)+1 - -L).toNat by omega] at he

end QFTModel.ONModel3D.StatisticalMechanics.CenterKernel
