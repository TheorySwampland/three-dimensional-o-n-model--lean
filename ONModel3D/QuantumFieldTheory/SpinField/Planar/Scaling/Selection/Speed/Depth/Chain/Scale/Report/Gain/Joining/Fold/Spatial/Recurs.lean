module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Spatial.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Spatial.Assemble
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Projection

/-! Read every homogeneous coefficient from the fixed-width reverse recursion
without changing the law or resetting the starting index. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Spatial

open Filter Finset MeasureTheory NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Green (discount discount_pos)
open Meet.Reading (positive)
open Recovery.Letter.Restart.Symmetry (Group3)
open Jet (Fields Laws Solvers input point)
open Word.Arm (Sampling)
open Real (exp)
open scoped Classical Topology
open Update.Ring (Step)
open Recovery.Letter (Word)
open WordJet (Direction)
open Meet.Taylor (table kernel)
open Recovery.Layer.Band.Tree (combine le_combine)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Posterior

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m : ℕ} {K : Channel (width m) A} {κ : ℝ}
    {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {q : ℕ → ℕ → Letters A} {hq : ∀ s i, Lower (q s i) κ}
    {S : ℕ → ℕ} {Y : Fields X q} {F : Laws A X S}
    {s z M t : ℕ} {x : X} {G : ℕ → Word A M → Direction}

def Evolves (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ s i, Lower (q s i) κ)
    (Y : Fields X q) (F : Laws A X S) (s : ℕ) (x : X) (z t : ℕ)
    (G : ℕ → Word A M → Direction) : Prop :=
  ∀ i < t, G (i+1) =
    reverseStep (table (q s (z+i)) (positive (hq s (z+i)) hκ) (box (combine M m)))
      (kernel (Meet.Terminal.support hc M))
      (Marginal.weight (fun d => (point hκ (hq s) (Y s x) (F s x) (z+i) d).1) (combine M m))
      (G i ∘ Recovery.Layer.Band.Tree.extract (le_combine M m))

theorem Evolves.recurs (h : Evolves hc hκ hq Y F s x z t G) :
    Recurs (parts G) (fun i => rules hc hκ hq Y F s x (z+i)) t := by
  intro i hi d
  unfold parts
  rw [h i hi,reverse_projection hc (positive (hq s (z+i)) hκ)
    (point hκ (hq s) (Y s x) (F s x) (z+i)) (le_refl M) (G i)]
  exact Word.Fold.Potential.Posterior.expand hc _ _ _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Spatial
end
