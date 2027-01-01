module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Projection

/-! Express each physical step as the same family of linear response operators used for localization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical

open Reference
open Meet.Taylor (kernel table)
open Recovery.Layer.Band.Tree (combine le_combine)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
open Marginal (energySeries weight)
open Update.Power (Pair)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m s n N : ℕ} {K : Channel (width m) A} {p : Letters A}
    (hc : Meet.Mixing.Interior K) (hp : ∀ S x, 0 < entries p S x)
    (y : ℕ → Pair A s)

theorem projection_step (h : n ≤ N) (g : Word A n → Direction) (d : ℕ) :
    (fun z => coeff d (reverseStep (table p hp (box (combine N m)))
      (kernel (Meet.Terminal.support hc N)) (Marginal.weight (fun j => (y j).1) (combine N m))
      (g ∘ Recovery.Layer.Band.Tree.extract (h.trans (le_combine N m))) z)) =
    ∑ j ∈ range (d+1), Posterior.coefficient hc hp y (d-j) n N ⟨h⟩
      (fun x => coeff j (g x)) := by
  rw [reverse_projection hc hp y h g]
  exact Posterior.expand hc hp y h g d


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
