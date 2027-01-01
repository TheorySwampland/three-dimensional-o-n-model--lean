module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Posterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Posterior.Coefficient

/-! Use the finite posterior of the physical channel for each sweep of the reverse law. -/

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

theorem reverse_projection (h : n ≤ N) (g : Word A n → Direction) :
    reverseStep (table p hp (box (combine N m))) (kernel (Meet.Terminal.support hc N))
        (Marginal.weight (fun j => (y j).1) (combine N m))
        (g ∘ Recovery.Layer.Band.Tree.extract (h.trans (le_combine N m))) =
      Posterior.projection hc hp y h g := by
  funext z
  simp only [reverseStep,average,Marginal.weight,Posterior.projection,Marginal.Grade.quotient,
    Marginal.Grade.mean,smul_eq_C_mul,Function.comp_apply]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
