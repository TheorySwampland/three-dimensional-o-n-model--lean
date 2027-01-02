module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Compare.Charge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Make all separated leg replacements in the presence of the same central test, retaining a uniform bound for the corrected word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Compare

open Finset PowerSeries WordJet TreeJet
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] {S : Finset Site}
    {Q : Model (↥S → A)} {T : Kernel (↥S → A) J} {P : Kernel (↥S → A) I}
    {k n : ℕ} {r δ η M H ε : ℝ} {v f : J → Direction} {X : I → Direction}

variable {ι : Type} [Fintype ι] {U : ι → Set Site} {W : Set Site}
    {R L : ι → Type} [∀ i, Fintype (R i)] [∀ i, Fintype (L i)]
    {V : ∀ i, Kernel (↥S → A) (R i)} {Y : ∀ i, Kernel (↥S → A) (L i)}
    {u : ∀ i, R i → Direction} {a b : ∀ i, L i → Direction}

theorem separated (hM : 1 ≤ M) (hη : 0 ≤ η)
    (hp : ∀ i, Pair Q k r (U i) (report (V i) (u i)) (report (Y i) (a i)) M η)
    (hs : Pairwise fun i j => Disjoint (U i) (U j))
    (hW : ∀ i, Disjoint (U i) W) (hX : Guard k r W (report P X) H) :
    testNorm k r (Q.law ((∏ i, report (V i) (u i))*report P X) -
      Q.law ((∏ i, report (Y i) (a i))*report P X)) ≤
        η*Fintype.card ι*M^(Fintype.card ι)*H := by
  have ht (i : ι) : Weight Q k r (U i) (report (V i) (u i)) (report (Y i) (a i)) M η 1 := by
    unfold Weight
    rw [pow_one,Nat.cast_one,mul_one]
    exact (hp i).mono (Set.Subset.refl _) le_rfl (le_mul_of_one_le_right hη hM)
  have hx := Weight.product univ (fun i _ => ht i) fun _ _ _ _ e => hs e
  have hd : Disjoint (⋃ i ∈ (univ : Finset ι), U i) W :=
    Set.disjoint_iUnion_left.mpr fun i => Set.disjoint_iUnion_left.mpr fun _ => hW i
  simpa only [sum_const,card_univ,smul_eq_mul,mul_one] using Pair.test hx hd hX

theorem corrected [DecidableEq ι] (hM : 1 ≤ M) (hH : 0 ≤ H) (hd : 0 ≤ δ)
    (ha : Q.Faithful ((Kernel.independent Y).join P) k r δ η)
    (hf : ∀ i o, testNorm k r (a i o) ≤ M)
    (hg : ∀ i o, testNorm k r (b i o) ≤ M)
    (hc : ∀ i, Q.fare (Y i) k r (b i-a i) ≤ ε)
    (hX : ∀ i, testNorm k r (X i) ≤ H) :
    testNorm k r (Q.law ((∏ i, report (Y i) (a i))*report P X) -
      Q.law ((∏ i, report (Y i) (b i))*report P X)) ≤
      ((1+δ)*(Fintype.card ι*ε*M^(Fintype.card ι)) + 2*η*M^(Fintype.card ι))*H := by
  have hm := zero_le_one.trans hM
  rw [report_independent,report_independent]
  exact correction ha hd (pow_nonneg hm _) hH (product_bound hm hf) (product_bound hm hg)
    hX (changed_fare Q Y b a hM hg hf hc)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Compare
end
