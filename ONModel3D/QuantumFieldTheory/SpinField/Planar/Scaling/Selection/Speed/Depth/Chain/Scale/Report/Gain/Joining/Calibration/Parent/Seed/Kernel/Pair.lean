module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Column.Class
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Law

/-! Test both ordered endpoints of the dual kernel by arbitrary functions of the two sets of unordered nodes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Kernel

open Finset Network Network.Flow
open Mark (Space word fill)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3)
open Experiment.Price (action_plain plain_turn)
open Turn.Column (readNodes read_word)
open Mark.Group (action)
open scoped Classical

variable {κ : Type} {F : Frame κ}

def PairInvariant (F : Frame κ) (M : Fin F.ends.count × Fin F.ends.count → ℝ) : Prop :=
  ∀ (g : Group3) (V : Finset Item → Finset Item → ℝ),
    (∑ i, M i * (polarity g.2 (F.topWord i.1 Frame.unit.2) * polarity g.2 (F.lowWord i.2) *
      V ((nodes (F.topWord i.1 Frame.unit.2)).image (Symmetry.Cube.item g))
        ((nodes (F.lowWord i.2)).image (Symmetry.Cube.item g)))) =
    ∑ i, M i * V (nodes (F.topWord i.1 Frame.unit.2)) (nodes (F.lowWord i.2))

def pair (V : Finset Item → Finset Item → ℝ) : Space ℝ →ₗ[ℝ] Space ℝ →ₗ[ℝ] ℝ :=
  (Finsupp.linearCombination ℝ
      (fun p : Multiset Mark.Leg => readNodes (V (p.toFinset.image Sum.inl)))).comp
    (AddMonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap

theorem pair_word (V : Finset Item → Finset Item → ℝ)
    {v w : Family} (hv : Plain v) (hw : Plain w) :
    pair V (word ℝ v) (word ℝ w) = V (nodes v) (nodes w) := by
  rw [pair,LinearMap.comp_apply,Grade.word_pins]
  let f := fun p : Multiset Mark.Leg => readNodes (V (p.toFinset.image Sum.inl))
  change Finsupp.linearCombination ℝ f (Finsupp.single (Letter.Period.Magnetic.Short.Free.pins v) (1:ℝ)) (word ℝ w) = _
  rw [Finsupp.linearCombination_single,one_smul]
  change readNodes (V ((Letter.Period.Magnetic.Short.Free.pins v).toFinset.image Sum.inl))
    (word ℝ w) = _
  rw [read_word _ hw]
  exact congrArg (fun x => V x (nodes w)) (Turn.content hv).symm

theorem pair_action (g : Group3) (V : Finset Item → Finset Item → ℝ)
    {v w : Family} (hv : Plain v) (hw : Plain w) :
    pair V (action ℝ g (word ℝ v)) (action ℝ g (word ℝ w)) =
      polarity g.2 v * polarity g.2 w *
      V ((nodes v).image (Symmetry.Cube.item g)) ((nodes w).image (Symmetry.Cube.item g)) := by
  rw [action_plain g hv,action_plain g hw,map_smul (pair V),LinearMap.smul_apply,map_smul,
    smul_eq_mul,smul_eq_mul,pair_word V (plain_turn g hv) (plain_turn g hw),
    Symmetry.Cube.nodes,Symmetry.Cube.nodes,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Kernel
end
