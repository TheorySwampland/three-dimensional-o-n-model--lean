module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Cylinder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Program.Erase

/-! A predicted test can be prepared on a larger box than the final experiment. Restriction keeps its error against every exterior test on the smaller box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Outward

open Finset Reference TreeJet WordJet
open Meet.Reading (project)
open Relay.Positive (Pull)
open scoped Classical

variable {A X I J : Type} [Fintype A] [Fintype I] [Fintype J]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Expansion ℕ A X} {s : ℕ} {t : ℤ} {x : X}
    {S Z : Finset Site} {D : Set Site} {r H η : ℝ} {k : ℕ}
    {P : Kernel (↥S → A) I} {P' : Kernel (↥Z → A) I}
    {T : Kernel (↥S → A) J} {T' : Kernel (↥Z → A) J}
    {f : I → Direction} {g : J → Direction} {h : S ⊆ Z}

omit [Fintype A] in
theorem restrict_report (hp : Pull h P P') (f : I → Direction) :
    report P' f = report P f ∘ project h := by
  funext a
  simp only [report,hp a,Function.comp_apply]

theorem restrict_prediction (hb : Baseline U s t) (hc : Consistent U s t)
    (hp : Pull h P P') (ht : Pull h T T')
    (hx : Located P D) (hy : Located T D)
    (hf : ∀ i, testNorm k r (f i) ≤ H) (hg : ∀ i, testNorm k r (g i) ≤ H)
    (he : Pair (table hb Z x) k r D (report P' f) (report T' g) H η) :
    Prediction (table hb S x) k r D T (report P f) g H η := by
  refine ⟨⟨hx.guard f he.left.nonneg hf,hy.guard g he.right.nonneg hg,he.nonneg,?_⟩,hg⟩
  intro V F R hv hF
  have hG : Guard k r V (F ∘ project h) R := by
    refine ⟨hF.nonneg,?_,fun a => hF.bound _⟩
    intro a b ha
    exact hF.region _ _ fun i hi => ha ⟨i.val,h i.property⟩ hi
  have hu := he.test hv hG
  rw [restrict_report hp,restrict_report ht] at hu
  rw [← Relay.table_project hb hc h x,← Relay.table_project hb hc h x]
  exact hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Outward
end
