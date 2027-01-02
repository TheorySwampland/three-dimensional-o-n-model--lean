module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Row.Signed

/-! Two forms of the endpoint transformation, with a magnetic colour and with only the diagram sign. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Row

open Finset Network Network.Flow
open Mark (Space word)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3)
open Calibration.Symmetry
open Experiment.Price (action_plain plain_turn rotate)
open Turn.Column (readNodes read_word)
open Mark.Group.Band (Covariant)
open Network.Eliminate (low bandTurn)
open Critical
open Calibration.Parent.Seed
open scoped Classical RealInnerProductSpace

variable {κ ι : Type} [Fintype κ] [Fintype ι] {Q : FieldLaw 2} {Δ P : ℝ}
    {sp : Spectrum Q Δ} {e : OrthonormalBasis κ ℝ (low Q Δ P)}
    {u : κ → ι → ℝ} {w : ι → Flow.Family}

theorem id_nodes (w : Flow.Family) : (nodes w).image (Cube.item 1) = nodes w := by
  rw [show Cube.item 1 = id from funext Cube.item_one,image_id]

theorem id_sign (w : Flow.Family) : polarity (1:Group3).2 w = 1 := by
  apply prod_eq_one
  intro i _
  split <;> rfl

variable (hw : ∀ i, Plain (w i))
    (hx : Covariant sp e (fun i => ∑ j, u i j • word ℝ (w j)))
    (hs : ∀ g : Group3, ∀ i j, nodes (w i) = nodes (w j) →
      polarity g.2 (w i) = polarity g.2 (w j))

include hw hx hs

theorem colour (p : ι → Fin 2 → ℝ)
    (he : ∀ (g : Group3) i j, (nodes (w i)).image (Cube.item g) = nodes (w j) →
      ∀ c, p i c = polarity g.2 (w i) * g.2.sign c * p j (g.2.perm c))
    (g : Group3) (c : Fin 2) :
    rotate sp e g (fun i => ∑ j, u i j * p j c) =
      g.2.sign c • (fun i => ∑ j, u i j * p j (g.2.perm c)) := by
  have hh (c : Fin 2) (i j : ι) (h : nodes (w i) = nodes (w j)) : p i c = p j c := by
    have e := he 1 i j ((id_nodes _).trans h) c
    rw [id_sign,one_mul] at e
    exact e.trans (one_mul _)
  exact signed hw hx g _ (fun i => p i c) (fun i => p i (g.2.perm c))
    (hh c) (hh _) (hs g) (fun i j h => he g i j h c)

theorem scalar (p : ι → ℝ)
    (he : ∀ (g : Group3) i j, (nodes (w i)).image (Cube.item g) = nodes (w j) →
      p i = polarity g.2 (w i) * p j) (g : Group3) :
    rotate sp e g (fun i => ∑ j, u i j * p j) = fun i => ∑ j, u i j * p j := by
  have hh (i j : ι) (h : nodes (w i) = nodes (w j)) : p i = p j := by
    have e := he 1 i j ((id_nodes _).trans h)
    rw [id_sign,one_mul] at e
    exact e
  simpa only [one_smul] using signed hw hx g 1 p p hh hh (hs g)
    (fun i j h => by rw [mul_one]; exact he g i j h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Row
end
