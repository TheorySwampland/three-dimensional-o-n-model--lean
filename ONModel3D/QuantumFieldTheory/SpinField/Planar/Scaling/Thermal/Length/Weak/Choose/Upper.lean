module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Choose.Price

/-! The paid prefixes of an ordinary bridge. Replacing the suffix
at every paid entrance cannot cost more than the deterministic budget
on the entire rejoined bridge, including returns to earlier windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open MeasureTheory NonGaussian NonGaussian.Bridge Arrival
open scoped ENNReal Classical

namespace Choose

variable {I E α : Type} {Z : Finset α} {f : α → ℝ} {A : α → I → Prop} {Q : ℝ}

theorem flag_sum (hf : ∀ z, 0 ≤ f z) (w : List I) :
    (∑ z ∈ Z, ENNReal.ofReal (f z) * flag Z f A Q z w) =
      ENNReal.ofReal (∑ z ∈ picked Z f A Q w, f z) := by
  rw [ENNReal.ofReal_sum_of_nonneg (fun z _ => hf z),picked,Finset.sum_filter]
  exact Finset.sum_congr rfl fun z _ => by
    unfold flag
    split <;> simp

variable [Fintype I] [Fintype E] [DecidableEq I] (G : Bridge.Graph I E) {q : I → ℝ}

theorem bill_upper (hq : 0 ≤ q) (a b v : I) (z : α) :
    bill Z f A Q G q a b z (fun j r => ENNReal.ofReal (response G r j v)) ≤
      ∑' w, flag Z f A Q z w * ordinary G q a v w := by
  refine le_trans ?_ (tsum_comp_le_tsum_of_injective
    (Cut.injective (hit := A z) (good := (· ≠ b)))
    (fun w => flag Z f A Q z w * ordinary G q a v w))
  rw [tsum_prod']
  refine tsum_le_tsum fun p => ?_
  simp only [flag_at]
  rw [ENNReal.tsum_mul_left, ← arrival_total G hq]
  exact le_rfl

theorem bill_budget (hq : 0 ≤ q) (a b v : I) (hf : ∀ z, 0 ≤ f z) {M : ℝ}
    (hm : ∀ w : List I, (∑ z ∈ picked Z f A Q w, f z) ≤ M) :
    (∑ z ∈ Z, ENNReal.ofReal (f z) *
      bill Z f A Q G q a b z (fun j r => ENNReal.ofReal (response G r j v))) ≤
        ENNReal.ofReal M * ENNReal.ofReal (response G q a v) := by
  refine (Finset.sum_le_sum fun z _ => mul_le_mul_right
    (bill_upper (Z := Z) (f := f) (A := A) (Q := Q) G hq a b v z) _).trans ?_
  simp_rw [← ENNReal.tsum_mul_left]
  rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable),
    ← ordinary_total G hq,← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun w => ?_
  simp only [← mul_assoc]
  rw [← Finset.sum_mul, flag_sum hf]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hm w)) _

end Choose
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
