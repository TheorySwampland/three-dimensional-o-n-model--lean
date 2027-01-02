module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Bundle.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Leg

/-! Retract the actual terminal predictions to their direct readings. The tested replacement has unit radius. The joint observation can be taken at a smaller radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Bundle

open Finset TreeJet WordJet
open WordJet.Refine (triangle)
open scoped Classical

variable {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι] {S : Finset Site}
    {I : ι → Type} [∀ i, Fintype (I i)]
    {Q : Model (↥S → A)} {k : ℕ} {r s M B η E δ τ : ℝ}
    {U : ι → Set Site} {T : ∀ i, Kernel (↥S → A) (I i)}
    {f g : ι → (↥S → A) → Direction}

variable {J : ι → Type} [∀ i, Fintype (J i)]
    {V : ∀ i, Kernel (↥S → A) (J i)}
    {u : ∀ i, J i → Direction} {v : ∀ i, I i → Direction}

theorem terminal (hM : 1 ≤ M) (hs : 0 ≤ s) (hr : s ≤ 1) (hδ : 0 ≤ δ)
    (ha : Q.Faithful (Kernel.independent T) k s δ τ)
    (hd : Pairwise fun i j => Disjoint (U i) (U j))
    (h : ∀ i, Relay.Positive.Leg Q (T i) (V i) (U i) k 1 M η (u i) (v i)) :
    testNorm k s (Q.law (∏ i, report (T i) (v i)) - Q.law (∏ i, report (V i) (u i))) ≤
      ((1+δ) * (Fintype.card ι * η) + 2*τ)*M^(Fintype.card ι) +
        η * Fintype.card ι * M^(Fintype.card ι) := by
  choose g hp hb he using fun i => (h i).replacement
  have hx := (Exchange.reduce hs hr _ _).trans (product hM hp hd)
  have hy : ∀ i, Q.fare (T i) k s (v i-g i) ≤ η := by
    intro i
    exact (sum_le_sum (fun o _ => mul_le_mul_of_nonneg_left
      (Exchange.reduce hs hr k _) (Q.charge_nonneg ..))).trans (he i)
  have hz := change_average Q T ha v g hM hδ
    (fun i y => (Exchange.reduce hs hr _ _).trans ((h i).bound y))
    (fun i y => (Exchange.reduce hs hr _ _).trans (hb i y)) hy
  rw [← neg_sub,map_neg_eq_map] at hx
  exact (triangle ..).trans (add_le_add hz hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Bundle
end
