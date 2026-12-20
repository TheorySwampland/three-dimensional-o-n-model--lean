module

public import ONModel3D.StatisticalMechanics.CenterKernel.Window
import ONModel3D.StatisticalMechanics.Prism.Ends

/-! The two-sided comparison translates a free column by one layer,
center-plane/record.md, lines 70–79 and center-kernel/durable.md, lines 3–30. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterKernel

open MeasureTheory LayerChain Prism

variable {N : ℕ+} {β : ℝ} {S : Finset Site}

theorem integral_both (hβ : 0 ≤ β) {k : Fin 3} {L : ℕ} (hL : 1 ≤ L)
    (hS : S ⊆ face k L) (F G : C(Pattern N S,ℝ)) (ω τ : SpinConfiguration N) :
    (∫ σ, pair k (-1) F G σ ∂(volumeLaw β (first k L) 0 ω).toMeasure) =
      ∫ σ, pair k 0 F G σ ∂(volumeLaw β (other k L .both) 0 τ).toMeasure := by
  have ha : first k L = column k (face k L) (-L) (L-1+1+L) := by
    rw [first, slab, ite_eq_left (by omega),
      show ((L : ℤ) - -L).toNat = L-1+1+L by omega]
  have hb : other k L .both = column k (face k L) (1-L) (L-1+1+L) := by
    change slab k L (1-L) (L+1) = _
    rw [slab, ite_eq_left (by omega),
      show ((L : ℤ)+1 - (1-L)).toNat = L-1+1+L by omega]
  have h := (edge_eq_volume hβ (face_flat k L) (-L) (L-1) L ω (pairTest hS F G)).trans
    (edge_eq_volume hβ (face_flat k L) (1-L) (L-1) L τ (pairTest hS F G)).symm
  simp only [← ha, ← hb, pairTest_apply, show -(L : ℤ) + ((L-1 : ℕ) : ℤ) = -1 by omega,
    show 1 - (L : ℤ) + ((L-1 : ℕ) : ℤ) = 0 by omega] at h
  exact h

end QFTModel.ONModel3D.StatisticalMechanics.CenterKernel
end
