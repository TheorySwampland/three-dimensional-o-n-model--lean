module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Trial

/-! If there are no report positions the original sample alone is sufficient. The empty products cost at most the common volume factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product

open Finset Filter
open QFTInfra.Foundation (Point)
open scoped Classical Topology

variable {I : Type} {p : I → Spot} {d : I → ℕ} {m n : ℕ} {H t : ℝ}

open Chain.Scale.Report.Gain.Joining
open Shield.Raw.Gate (Financed Account probe)
open Shield.Raw (Evidence)
open Shield.Frontier (moment reading)
open MeasureTheory StatisticalMechanics Real Growth.Private

variable {A U : Type} [Fintype A] [Fintype U] [Fintype I]
    {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem no_sites [IsEmpty I] (v : Volume ν A U m) (i n : ℕ)
    (R : I → Set (Point 2)) (κ δ : ℝ) {e : ℝ} (he : 0 ≤ e) :
    Financed v i n R κ δ e := by
  intro T f _ _
  have hμ : IsProbabilityMeasure v.weight.law := v.weight_prob
  refine ⟨v,fun _ _ => rfl,⟨⟨isEmptyElim,isEmptyElim,isEmptyElim,isEmptyElim,
    fun i => isEmptyElim i,fun i => isEmptyElim i,fun i => isEmptyElim i,?_,?_⟩⟩⟩ <;>
    intro S <;> rw [Subsingleton.elim S ∅] <;>
    simpa [moment,reading] using Real.one_le_exp he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
