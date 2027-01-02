module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Local.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Refine.Reference
import Mathlib.Tactic.Positivity

/-! Pay for the raw factors only in the exterior test. After all legs have been replaced, the change of the forecasts is priced by the individual marginals of one joint measurement. -/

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

omit [DecidableEq ι] in
theorem product (hM : 1 ≤ M) (h : ∀ i, Pair Q k r (U i) (f i) (g i) M η)
    (hd : Pairwise fun i j => Disjoint (U i) (U j)) :
    testNorm k r (Q.law (∏ i, f i) - Q.law (∏ i, g i)) ≤
      η * Fintype.card ι * M^(Fintype.card ι) := by
  have hw (i) : Weight Q k r (U i) (f i) (g i) M η 1 := by
    rw [Weight,pow_one,Nat.cast_one,mul_one]
    exact (h i).mono (Set.Subset.refl _) le_rfl
      (le_mul_of_one_le_right (h i).nonneg hM)
  have hh := Weight.product univ (fun i _ => hw i) (fun _ _ _ _ he => hd he)
  simpa only [sum_const,card_univ,smul_eq_mul,mul_one] using Pair.close hh

/-- The first and last changes are made at radius r. The pair of joint forecasts
is compared at the smaller radius s and with the smaller per-leg bound B. -/
theorem measured (hM : 1 ≤ M) (hB : 1 ≤ B) (hs : 0 ≤ s) (hr : s ≤ r) (hδ : 0 ≤ δ)
    (ha : Q.Faithful (Kernel.independent T) k s δ τ)
    (hd : Pairwise fun i j => Disjoint (U i) (U j))
    (u v : ∀ i, I i → Direction)
    (hf : ∀ i, Pair Q k r (U i) (f i) (report (T i) (u i)) M η)
    (hg : ∀ i, Pair Q k r (U i) (g i) (report (T i) (v i)) M η)
    (hu : ∀ i y, testNorm k s (u i y) ≤ B) (hv : ∀ i y, testNorm k s (v i y) ≤ B)
    (hc : ∀ i, Q.fare (T i) k s (u i-v i) ≤ E) :
    testNorm k s (Q.law (∏ i, f i) - Q.law (∏ i, g i)) ≤
      η * Fintype.card ι * M^(Fintype.card ι) +
        (((1+δ) * (Fintype.card ι * E) + 2*τ)*B^(Fintype.card ι) +
        η * Fintype.card ι * M^(Fintype.card ι)) := by
  have h₁ := (Exchange.reduce hs hr _ _).trans (product hM hf hd)
  have h₂ := (Exchange.reduce hs hr _ _).trans (product hM hg hd)
  have h₃ := change_average Q T ha u v hB hδ hu hv hc
  rw [← neg_sub,map_neg_eq_map] at h₂
  exact (triangle ..).trans (add_le_add h₁ ((triangle ..).trans (add_le_add h₃ h₂)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Bundle
end
