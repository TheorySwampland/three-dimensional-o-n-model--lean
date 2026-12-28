module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Choose.Price

/-! A lower budget from successful windows of retained field paths.
The contribution of a discarded path is zero and no change of path
measure or normalization is made at the stopping boundary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open MeasureTheory NonGaussian NonGaussian.Bridge Arrival
open scoped ENNReal Classical

namespace Choose

variable {I E α : Type} {Z : Finset α} {f : α → ℝ} {A B : α → I → Prop} {Q C : ℝ}

theorem useful_sum (hf : ∀ z, 0 ≤ f z) (w : List I) :
    (∑ z ∈ Z, ENNReal.ofReal (f z) * (flag Z f A Q z w * mark (B z) w)) =
      ENNReal.ofReal (∑ z ∈ useful Z f A Q B w, f z) := by
  rw [ENNReal.ofReal_sum_of_nonneg (fun z _ => hf z), useful,picked,
    Finset.sum_filter,Finset.sum_filter]
  exact Finset.sum_congr rfl fun z _ => by
    by_cases ha : eligible Z f A Q z w <;> by_cases hb : ∃ i ∈ w, B z i <;>
      simp [flag,mark,ha,hb]

variable [Fintype I] [Fintype E] [DecidableEq I] (G : Bridge.Graph I E)
    {q : I → ℝ} {a b : I} {T : I → Prop} {d : (I → ℝ) → ℝ} {ε : ℝ}

theorem bill_lower (hq : 0 ≤ q) (hC : 0 ≤ C) (hf : ∀ z, 0 ≤ f z)
    (hd : Measurable d) (ha : Antitone d) (hb : ∀ z, ¬ B z b)
    (hs : ∀ z i, B z i → A z i)
    (hw : ∀ w, stopped G q a b d ε w ≠ 0 → (∃ y ∈ w, T y) →
      Q ≤ C * ∑ z ∈ useful Z f A Q B w, f z) :
    ENNReal.ofReal Q * Loss.kept G q a b T d ε ≤
      ENNReal.ofReal C * ∑ z ∈ Z, ENNReal.ofReal (f z) *
        bill Z f A Q G q a b z (fun j r => if d r ≤ ε then reach G r j b (B z) else 0) := by
  refine le_trans ?_ (mul_le_mul_right (Finset.sum_le_sum fun z _ => mul_le_mul_right
    (contribution (Z := Z) (Q := Q) (f := f) G hq a (hb z) (hs z) hd ha ε) _) _)
  rw [kept_eq]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable),
    ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun w => ?_
  by_cases hz : stopped G q a b d ε w = 0
  · rw [hz,mul_zero,mul_zero]
    exact zero_le
  by_cases ht : ∃ y ∈ w, T y
  · rw [mark, ite_eq_left ht,one_mul]
    have h := ENNReal.ofReal_le_ofReal (hw w hz ht)
    rw [ENNReal.ofReal_mul hC,← useful_sum hf] at h
    refine (mul_le_mul_left h (stopped G q a b d ε w)).trans_eq ?_
    rw [mul_assoc,Finset.sum_mul]
    simp only [mul_assoc]
  · rw [mark,ite_eq_right ht,zero_mul,mul_zero]
    exact zero_le

end Choose
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
