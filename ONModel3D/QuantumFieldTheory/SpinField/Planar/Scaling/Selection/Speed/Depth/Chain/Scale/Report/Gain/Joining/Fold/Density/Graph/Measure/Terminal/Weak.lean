module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Terminal.Mean
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Test the product of terminal replacements against one common exterior function. The domains of the interior legs must be pairwise disjoint and disjoint from the exterior support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure.Terminal

open Finset TreeJet WordJet
open WordJet.Refine (triangle)
open Real (exp)
open scoped Classical

variable {A ι E : Type} [Fintype A] [Fintype ι] [DecidableEq ι] [Fintype E] {S : Finset Site}
    {I : ι → Type} [∀ i, Fintype (I i)]
    {J : ι → Type} [∀ i, Fintype (J i)]
    {Q : Model (↥S → A)} {k : ℕ} {r s M B η δ τ : ℝ}
    {U : ι → Set Site} {T : ∀ i, Kernel (↥S → A) (I i)}
    {V : ∀ i, Kernel (↥S → A) (J i)}
    {u : ∀ i, J i → Direction} {v : ∀ i, I i → Direction}
    {P : Kernel (↥S → A) E} {a : E → Direction}
    {W : Set Site} {Y : (↥S → A) → Direction}

omit [DecidableEq ι] in
theorem test {f g : ι → (↥S → A) → Direction}
    (hM : 1 ≤ M) (h : ∀ i, Pair Q k 1 (U i) (f i) (g i) M η)
    (hd : Pairwise fun i j => Disjoint (U i) (U j))
    (hw : ∀ i, Disjoint (U i) W) (hY : Guard k 1 W Y B) :
    testNorm k 1 (Q.law (Y * ∏ i, f i) - Q.law (Y * ∏ i, g i)) ≤
      B * (η * Fintype.card ι * M^(Fintype.card ι)) := by
  have h₀ (i) : Weight Q k 1 (U i) (f i) (g i) M η 1 := by
    rw [Weight,pow_one,Nat.cast_one,mul_one]
    exact (h i).mono (Set.Subset.refl _) le_rfl
      (le_mul_of_one_le_right (h i).nonneg hM)
  have h₁ := Weight.product univ (fun i _ => h₀ i) (fun _ _ _ _ he => hd he)
  have h₂ : Disjoint (⋃ i ∈ (univ : Finset ι), U i) W :=
    Set.disjoint_iUnion_left.mpr fun i => Set.disjoint_iUnion_left.mpr fun _ => hw i
  rw [mul_comm Y,mul_comm Y,mul_comm B]
  simpa only [sum_const,card_univ,smul_eq_mul,mul_one] using Pair.test h₁ h₂ hY

theorem measured (hM : 1 ≤ M) (hs : 0 ≤ s) (hr : s ≤ 1) (hδ : 0 ≤ δ)
    (ha : Q.Faithful (P.join (Kernel.independent T)) k s δ τ)
    (hd : Pairwise fun i j => Disjoint (U i) (U j))
    (hw : ∀ i, Disjoint (U i) W)
    (hY : Guard k 1 W (report P a) B) (hb : ∀ e, testNorm k 1 (a e) ≤ B)
    (h : ∀ i, Relay.Positive.Leg Q (T i) (V i) (U i) k 1 M η (u i) (v i)) :
    testNorm k s (Q.law (report P a * ∏ i, report (T i) (v i)) -
      Q.law (report P a * ∏ i, report (V i) (u i))) ≤
      B * (((1+δ) * (Fintype.card ι * η) + 2*τ)*M^(Fintype.card ι) +
        η * Fintype.card ι * M^(Fintype.card ι)) := by
  choose g hp hg he using fun i => (h i).replacement
  have hx := (Exchange.reduce hs hr _ _).trans (test hM hp hd hw hY)
  have hy : ∀ i, Q.fare (T i) k s (v i-g i) ≤ η := by
    intro i
    exact (sum_le_sum (fun o _ => mul_le_mul_of_nonneg_left
      (Exchange.reduce hs hr k _) (Q.charge_nonneg ..))).trans (he i)
  have hz := mean ha hY.nonneg (fun y => (Exchange.reduce hs hr k _).trans (hb y))
    v g hM hδ (fun i y => (Exchange.reduce hs hr _ _).trans ((h i).bound y))
    (fun i y => (Exchange.reduce hs hr _ _).trans (hg i y)) hy
  rw [← neg_sub,map_neg_eq_map] at hx
  rw [mul_add B]
  exact (triangle ..).trans (add_le_add hz hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure.Terminal
end
