module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pattern.Definition

/-! The uniform sign average is compatible with a family bound before
averaging. Neither estimate takes a supremum over the family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pattern

variable {V : Type} [Fintype V] [DecidableEq V]

def weight (X : Test V) := ∑ u, ∑ v, X u v

def score (D F : Test V) := ∑ u, ∑ v, F u v * D u v

def entries (V : Type) [Fintype V] [DecidableEq V] : ℝ := (Fintype.card (V → Bool) : ℝ)^2

theorem entries_pos (V : Type) [Fintype V] [DecidableEq V] : 0 < entries V := by
  unfold entries
  positivity

theorem weight_nonneg {X : Test V} (h : ∀ u v, 0 ≤ X u v) : 0 ≤ weight X :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => h _ _

theorem mean_nonneg (F : Test V) : 0 ≤ mean F :=
  div_nonneg (weight_nonneg (X := fun u v => |F u v|) (fun _ _ => abs_nonneg _)) (entries_pos V).le

theorem mean_entries (F : Test V) : mean F * entries V = ∑ u, ∑ v, |F u v| :=
  div_mul_cancel₀ _ (entries_pos _).ne'

theorem sum_constant (V : Type) [Fintype V] [DecidableEq V] (A : ℝ) :
    (∑ _u : V → Bool, ∑ _v : V → Bool, A) = A * entries V := by
  simp [entries]
  ring

theorem sum_mean_le {ι : Type} [Fintype ι] (F : ι → Test V) {B : ℝ}
    (h : ∀ u v, ∑ i, |F i u v| ≤ B) : (∑ i, mean (F i)) ≤ B := by
  apply le_of_mul_le_mul_right _ (entries_pos V)
  rw [Finset.sum_mul,← sum_constant]
  simp only [mean_entries]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun u _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun v _ => h u v

def exchange (F : Test V) : Test V := fun u v => F v u

omit [Fintype V] [DecidableEq V] in
theorem exchange_exchange (F : Test V) : exchange (exchange F) = F := rfl

theorem weight_exchange (X : Test V) : weight (exchange X) = weight X :=
  Finset.sum_comm

theorem mean_exchange (F : Test V) : mean (exchange F) = mean F := by
  unfold mean exchange
  rw [Finset.sum_comm]

theorem score_exchange (D F : Test V) :
    score (exchange D) (exchange F) = score D F := Finset.sum_comm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pattern
end
