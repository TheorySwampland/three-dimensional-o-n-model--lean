module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Rectangle
import Mathlib.Tactic.Ring
/-! The diagonal powers of the scalar inverse split exactly, including overlap within each component. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final

open Finset
open scoped Classical

open Translation.Reversal (divide recover recurrence Regular marginal convolution pressure diagonal)

variable {E F G : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    [AddCommGroup G] [Module ℂ G]
    {t : ℂ} {a : Finset Site → ℂ}
    {X Y A B : Finset Site}

def Multiplicative (a : Finset Site → ℂ) (X Y : Finset Site) :=
  ∀ P ⊆ X, ∀ Q ⊆ Y, a (P ∪ Q) = a P * a Q

theorem marginal_union (hd : Disjoint X Y) (h : Multiplicative a X Y)
    (ha : A ⊆ X) (hb : B ⊆ Y) :
    marginal t a (X ∪ Y) (A ∪ B) = marginal t a X A * marginal t a Y B := by
  simp only [marginal,sum_filter]
  rw [rectangle hd,sum_mul]
  refine sum_congr rfl fun P hp => ?_
  rw [mul_sum]
  refine sum_congr rfl fun Q hq => ?_
  have hp' := mem_powerset.mp hp
  have hq' := mem_powerset.mp hq
  have he : A ∪ B ∪ (P ∪ Q) = X ∪ Y ↔ A ∪ P = X ∧ B ∪ Q = Y := by
    rw [show A ∪ B ∪ (P ∪ Q) = A ∪ P ∪ (B ∪ Q) by ext; simp only [mem_union]; tauto]
    exact covers hd (union_subset ha hp') (union_subset hb hq')
  by_cases h₁ : A ∪ P = X
  · by_cases h₂ : B ∪ Q = Y
    · rw [ite_eq_left (he.mpr ⟨h₁,h₂⟩),ite_eq_left h₁,ite_eq_left h₂,
        card_union_of_disjoint (hd.mono ha hb),card_union_of_disjoint (hd.mono hp' hq'),
        card_union_of_disjoint hd,h P hp' Q hq']
      have hx : X.card ≤ A.card + P.card := by rw [← h₁]; exact card_union_le ..
      have hy : Y.card ≤ B.card + Q.card := by rw [← h₂]; exact card_union_le ..
      rw [show A.card+B.card+(P.card+Q.card)-(X.card+Y.card) =
        (A.card+P.card-X.card)+(B.card+Q.card-Y.card) by omega,pow_add]
      ring
    rw [ite_eq_right (fun hh => h₂ (he.mp hh).2),ite_eq_right h₂,mul_zero]
  rw [ite_eq_right (fun hh => h₁ (he.mp hh).1),ite_eq_right h₁,zero_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final
end
