module

public import ONModel3D.StatisticalMechanics.Prism.Kernel
import ONModel3D.StatisticalMechanics.PhaseDiagram.Split

/-! Restriction to an insertion window and its complement, as in
ising-ii/prism/layer.md, lines 31–47. Both the interlayer kernel and
the independent reference split along this partition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism.Spectrum

open MeasureTheory PhaseDiagram

variable {N : ℕ+} {S B : Finset Site}

def cut (h : S ⊆ B) : C(Pattern N B, Pattern N S) :=
  ⟨Finset.restrict₂ (π := fun _ => Spin N) h, Finset.continuous_restrict₂ h⟩

theorem cut_apply (h : S ⊆ B) (x : Pattern N B) (i : ↥S) :
    cut h x i = x ⟨i.val, h i.property⟩ := rfl

private def splitIndex (h : S ⊆ B) : ↥S ⊕ ↥(B \ S) ≃ ↥B :=
  (Equiv.Finset.union S (B \ S) Finset.disjoint_sdiff).trans
    (Equiv.subtypeEquivRight fun x => by rw [Finset.union_sdiff_of_subset h])

theorem kernel_split (h : S ⊆ B) (β : ℝ) (x y : Pattern N B) :
    kernel N B β x y = kernel N S β (cut h x) (cut h y) *
      kernel N (B \ S) β (cut Finset.sdiff_subset x) (cut Finset.sdiff_subset y) := by
  rw [kernel_prod, kernel_prod, kernel_prod,
    ← Equiv.prod_comp (splitIndex h), Fintype.prod_sum_type]
  rfl

theorem integral_cut_pair (h : S ⊆ B) (F : Pattern N S × Pattern N (B \ S) → ℝ) :
    (∫ x, F (cut h x, cut Finset.sdiff_subset x) ∂reference N B) =
      ∫ p, F p ∂(reference N S).prod (reference N (B \ S)) := by
  rw [← (joinSpins_preserving N (splitIndex h)).integral_comp'
    (fun x => F (cut h x, cut Finset.sdiff_subset x))]
  apply integral_congr_ae
  filter_upwards with p
  rcases p with ⟨x, y⟩
  exact congrArg F (Prod.ext (funext (joinSpins_left (splitIndex h) x y))
    (funext (joinSpins_right (splitIndex h) x y)))

theorem integral_cut (h : S ⊆ B) (f : C(Pattern N S, ℝ)) (g : C(Pattern N (B \ S), ℝ)) :
    (∫ x, f (cut h x) * g (cut Finset.sdiff_subset x) ∂reference N B) =
      (∫ x, f x ∂reference N S) * ∫ y, g y ∂reference N (B \ S) :=
  (integral_cut_pair h (fun p => f p.1 * g p.2)).trans (integral_prod_mul f g)

end QFTModel.ONModel3D.StatisticalMechanics.Prism.Spectrum
end
end
