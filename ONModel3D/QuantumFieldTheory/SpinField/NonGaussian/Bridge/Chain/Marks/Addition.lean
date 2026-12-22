module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Marks.Count

/-! Linearity of the active part isolates the loss in its terminal reading. Only this loss needs comparison with a full time moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Marks

open MeasureTheory Filter Set
open scoped ENNReal Topology
variable {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J]
  {b c : Kernel I} {F H : Reading I} {q r u : I → ℝ} {v : J → I → ℝ≥0∞}
  {S T : Finset J} {k n j : ℕ}

theorem active_add (b : Kernel I) (v : J → I → ℝ≥0∞) (j : ℕ) (S : Finset J)
    (hf : Measurable F) (H : Reading I) :
    active b v j S (F+H) = active b v j S F + active b v j S H := by
  induction j generalizing S with
  | zero =>
    simp only [active]
    split <;> simp
  | succ j ih =>
    funext q
    simp only [active,ih,Pi.add_apply,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun U _ =>
      act_add _ (active_measurable b v _ _ hf) _ q

theorem active_gap (b : Kernel I) (v : J → I → ℝ≥0∞) (j : ℕ) (S : Finset J)
    (hf : Measurable F) (hh : Measurable H) (hq : 0 ≤ q) {G : Reading I}
    (he : ∀ r, 0 ≤ r → r ≤ q → G r ≤ F r + H r) :
    active b v j S G q ≤ active b v j S F q + counted b v j S H q := by
  refine (active_mono b v j S (H := F+H) hq he).trans ?_
  rw [active_add _ _ _ _ hf,Pi.add_apply]
  exact add_le_add le_rfl (active_le _ _ _ _ hh q)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Marks
end
