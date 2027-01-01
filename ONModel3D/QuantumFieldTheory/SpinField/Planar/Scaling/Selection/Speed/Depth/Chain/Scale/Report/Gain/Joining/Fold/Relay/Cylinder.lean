module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Common.Response

/-! Restrict a signed reading with position-dependent power series by expanding the fibers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay

open Finset PowerSeries WordJet TreeJet Reference
open Meet.Reading (project)
open scoped Classical

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X} {s j : ℕ} {n : ℤ} {S T : Finset Site}

def atomWeight {I : Type} (w i : I) : ℝ := if i = w then 1 else 0

theorem decompose {Ω I : Type} [Fintype Ω] [Fintype I] (Q : Model Ω)
    (p : Ω → I) (F : I → Direction) :
    Q.law (F ∘ p) = ∑ i, Q.raw (atomWeight i ∘ p) * F i := by
  simp only [Model.raw,Model.law,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simp [atomWeight,apply_ite]

theorem table_project (h : Baseline U s n) (hc : Consistent U s n)
    (ht : S ⊆ T) (x : X) (F : (↥S → A) → Direction) :
    (table h T x).law (F ∘ project ht) = (table h S x).law F := by
  rw [decompose,← Function.comp_id F,decompose]
  apply sum_congr rfl
  intro w _
  rw [table_raw,table_raw]
  congr 1
  simpa only [Function.comp_id] using (congrFun (hc ht (atomWeight w)) x).symm

theorem center_project (h : Baseline U s n) (hc : Consistent U s n)
    (ht : S ⊆ T) (x : X) (F : (↥S → A) → Direction) :
    center (table h T x) (F ∘ project ht) = center (table h S x) F ∘ project ht := by
  have he := table_project h hc ht x (1 : (↥S → A) → Direction)
  change (table h T x).law 1 = _ at he
  funext a
  simp only [Function.comp_apply,center,table_project h hc ht,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay
end
