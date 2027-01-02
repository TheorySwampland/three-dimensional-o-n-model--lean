module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Still.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Slice

/-! The ambient expansion charges the exterior sample by its actual original letter marginal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Still

open Finset PowerSeries WordJet TreeJet Critical Reference
open Meet.Reading (project)
open Meet.Erase (inputs)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Real (exp)
open scoped Classical

variable {A X : Type} [Fintype A] {m j k g N : ℕ} {K : Channel (width m) A}
    {Y : Signal.Mark → ℕ × Finset Site} {mark : Fin 2 → A → ℝ}
    {w : List Signal.Mark} {S : Finset Site} {U : Set Site}
    {B r ε δ : ℝ}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : Profile.Panel A} {G : T.Test → X → Direction}
    {x : X} {E : Finset T.I} {n : ℕ} {H M : ℝ}
open Meet.Mixing (mean)

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {W : ℤ → Reference.Expansion ℕ A X}
    {q : Letters A} {s : ℕ} {t : ℤ}

theorem arrived (h : Survey.sites K Y w ⊆ S)
    (hb : Baseline W s t) (he : ∀ V, Profile.base ∘ Profile.test W s t (S := V) = mean q V)
    (x : X) (o : Survey.Record Y w A) :
    (TreeJet.table hb S x).charge (channel h) o =
      mean q (Survey.sites K Y w) (Survey.joint K Y w o) := by
  rw [Model.charge,TreeJet.table_mass]
  exact (congrFun (he S) _).trans (Survey.push_project q h (Survey.joint K Y w o))

theorem measured (h : Survey.sites K Y w ⊆ S)
    (hb : Baseline W s t) (he : ∀ V, Profile.base ∘ Profile.test W s t (S := V) = mean q V)
    (x : X) (mark : Fin 2 → A → ℝ) (v : Survey.Record Y w A → ℝ) :
    let T := Survey.panel K Y mark w
    ∑ o, (TreeJet.table hb S x).charge (channel h) o * v o =
      ∑ o ∈ T.atoms, mean q T.sites (T.joint o)*v o :=
  sum_congr rfl fun o _ => congrArg (· * v o) (arrived h hb he x o)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Still
end
