module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Arrival.Kernel

/-! Price a chosen set of additional ordinary inputs, independently of the unused stopped letters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune

open Finset Network Network.Flow
open Roster (Words)
open Slot (Mass)
open scoped Classical

variable {κ C : Type} [Fintype C] {F : Frame κ} {u : ℝ}
    (W : C → Mass F u) {X : Finset Site}
set_option maxHeartbeats 800000

def expense (x : Words C X) := ∏ i, ‖W (x i)‖

omit [Fintype C] in
theorem expense_nonneg (x : Words C X) : 0 ≤ expense W x :=
  prod_nonneg fun _ _ => norm_nonneg _

theorem product_sum {I : Type} [Fintype I] :
    (∑ x : I → C, ∏ i, ‖W (x i)‖) = Activity.size W ^ Fintype.card I := by
  rw [← Fintype.prod_sum (κ := fun _ : I => C) (fun _ a => ‖W a‖),
    prod_const,card_univ]
  rfl

theorem expenses (X : Finset Site) :
    (∑ x : Words C X, expense W x) = Activity.size W ^ X.card := by
  have he := product_sum (I := ↥X) W
  rw [Fintype.card_coe] at he
  refine Eq.trans ?_ he
  exact sum_congr (Arrival.same_range _ _) (fun _ _ => rfl)

theorem combine_prices {I : Type} [Fintype I] {L : I → Type}
    [∀ i, Fintype (L i)] [∀ i, Nonempty (L i)]
    {A V : ℝ} (hA : 0 ≤ A) (p f : ∀ i, L i → ℝ)
    (hp : ∀ i c, 0 ≤ p i c) (hf : ∀ i c, 0 ≤ f i c)
    (h₁ : ∀ i, ∑ c, p i c ≤ A) (h₂ : ∀ c : (∀ i, L i), (∑ i, f i (c i)) ≤ V) :
    (∑ i, ∑ c, p i c * f i c) ≤ A * V := by
  have hx (i : I) : ∃ a : L i, ∀ c, f i c ≤ f i a := by
    obtain ⟨a,_,ha⟩ := exists_max_image univ (f i) univ_nonempty
    exact ⟨a,fun c => ha c (mem_univ _)⟩
  choose c hc using hx
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h₂ c) hA)
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h₁ i) (hf i _))
  rw [sum_mul]
  exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hc i a) (hp i a)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune
end
