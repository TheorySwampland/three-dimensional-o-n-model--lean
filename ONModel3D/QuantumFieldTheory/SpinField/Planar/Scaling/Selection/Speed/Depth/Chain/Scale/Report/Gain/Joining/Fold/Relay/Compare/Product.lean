module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Compare.Exterior
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Pass from an entire raw marked word to its finite signed report with a single exponential error. -/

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

def loss (n : ℕ) (M H δ η : ℝ) :=
  (n*(2+δ)+2)*η*M^n*H

theorem product [DecidableEq ι] (hM : 1 ≤ M) (hη : 0 ≤ η) (hd : 0 ≤ δ)
    (h : ∀ i, Positive.Leg Q (Y i) (V i) (U i) k r M η (u i) (b i))
    (ha : Q.Faithful ((Kernel.independent Y).join P) k r δ η)
    (hs : Pairwise fun i j => Disjoint (U i) (U j)) (hW : ∀ i, Disjoint (U i) W)
    (hp : Located P W) (hH : 0 ≤ H) (hX : ∀ i, testNorm k r (X i) ≤ H) :
    testNorm k r (Q.law ((∏ i, report (V i) (u i))*report P X) -
      Q.law ((∏ i, report (Y i) (b i))*report P X)) ≤ loss (Fintype.card ι) M H δ η := by
  choose a hp' hb hc using fun i => (h i).replacement
  have h₁ := separated hM hη hp' hs hW (hp.guard X hH hX)
  have h₂ := corrected hM hH hd ha hb (fun i => (h i).bound) hc hX
  rw [← sub_add_sub_cancel _ (Q.law ((∏ i, report (Y i) (a i))*report P X)) _]
  exact (map_add_le_add ..).trans ((add_le_add h₁ h₂).trans_eq (by unfold loss; ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Compare
end
