module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Field.Cut.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Field.Indexed


/-! The local hypotheses for a moving density and the uniform conditional error for arbitrary bounded tests of the sheet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Field.Cut

open Finset PowerSeries WordJet WordJet.Refine UniqueCFT.Report Reference Marginal
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (extract)
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Balance hiding weight
open Update (Layers)
open Meet.Taylor (table)
open Word.Survey (Sheet)
open Real (exp)
open scoped Classical

variable {A : Type} {k N n r : ℕ} {D δ : ℝ}
    {H : ℕ → Layers A}

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} (hq : ∀ S x, 0 < entries q S x)

def Fits (q : Letters A) (hq : ∀ S x, 0 < entries q S x)
    (k N n : ℕ) (H : ℕ → Layers A) (C E : ℝ) :=
  let p := table q hq (box (4*N))
  let P := term H N n
  (∀ u y, constantCoeff (P u y) = 0) ∧ Applies n P ∧
  (∀ u, ∑ y, entries q (box (4*N)) y * (1+testNorm k 1 (P u y))^(exponent k) ≤ C) ∧
  ∀ f : Word A (4*N) → ℝ, (∀ y, |f y| ≤ 1) →
    let g := fun y => PowerSeries.C (f y)
    BoundedJet p k 2 E
      (fun y => conditional p.mass (curtain N) (Marginal.weight H (4*N)) g y -
        conditional p.mass (curtain N) (Shield.density univ P) g y)

theorem fits (hh : Homogeneous q) (hd : 0 < δ) (hD : 0 < D)
    (h : ∀ i < k, Decays q (order k) δ D (H i)) {E C : ℝ}
    (h₁ : (1+slot k N D)^(exponent k) ≤ C)
    (h₂ : coefficient k N D * exp (-(δ * cap N n)) ≤ E) :
    Fits q hq k N n H C E := by
  refine ⟨zero H N n,applies H N n,fun u => ?_,fun f hf => ?_⟩
  · have he : max 1 (exponent k) ≤ order k :=
      (max_le_max (by decide : 1 ≤ 2) le_rfl).trans (le_max_left ..)
    exact (term_moment hq hh hd hD (fun i hi => (h i hi).mono he le_rfl le_rfl) n u).trans h₁
  exact (Cut.compare hq hh hd hD h N n hf).mono h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Field.Cut
end
