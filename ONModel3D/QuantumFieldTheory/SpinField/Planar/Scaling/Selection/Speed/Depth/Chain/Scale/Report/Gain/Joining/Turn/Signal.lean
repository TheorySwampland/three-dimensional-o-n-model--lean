module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Mixture
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Vector

/-! For a fixed finite input signal transfer the signed graph through the fitted product. No downstream registration convention enters the argument. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn


open Network Network.Flow
open Slot (Local Mass)
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 site)
open Acceleration
open Calibration.Symmetry
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r : ℝ} {X Y : Finset Site}
    {η : Wide} {g : Group3}

open Slot (Room scale)
open Acceleration.Menu (graph fold_apply wordGraph Fits location)
open Experiment.Price (shape pins Moves ClearAt)
open Letter.Period.Magnetic.Placement (Layout)
open Recovery.Letter.Restart.Symmetry (point_linear point_linear_apply)
open Speed.Depth.Radial.Magnetic.Word.Cut.Free (functional functional_finset)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
variable {γ : ℝ} {h : Room F u η γ} {m j n : ℕ} {p q : Flow.Pattern}
    {L : Mass F u →L[ℝ] ℝ} (ht : Tested L) (hp : Calibration.Gap.Fan.Permutes η L)
    (V : Fin 2 → Mass F u)

variable {V} (hs : Spins η V)
include hs

include ht hp in
theorem mixed_turn (h : Room F u η γ) (g : Group3)
    (hf : Fits F u r m j n p)
    (hr : ∀ i, Experiment.Price.Clear ((width m:ℝ) • (((scale F j).val/r) • p.point i))) :
    mixed V h r m j n L (Mark.Group.action ℝ g (Mark.word ℝ (p.at F.ends.unit Frame.unit))) =
      L (Cube.push g (wordGraph h p r m j n V)) := by
  obtain ⟨hq,hm⟩ := Experiment.Price.fit_turn g hf hr
  rw [Mark.Group.action_pattern,map_smul,Algebra.algebraMap_self,RingHom.id_apply,
    mixed_word ht hp V hq,wordGraph,wordGraph,dite_eq_left hq,dite_eq_left hf]
  have h₀ := shift_product h hm (V ∘ p.color)
  rw [h₀ L ht hp]
  have h₁ := Spatial.same_product h hq.layout (fun i => hs g (p.color i))
  simp only [Function.comp_apply]
  erw [h₁ L ht hp,(hq.layout.product η h.fit.one h.upper).map_smul_univ
    (fun i => g.2.sign (p.color i)) (fun i => V (g.2.perm (p.color i))),map_smul]
  rfl

theorem graph_fixed [Fintype κ] (hf : ∀ i, Fits F u r m j n (F.ends.inner i))
    (hr : ClearAt F r) (a : κ → ℝ) (ha : Experiment.Price.Fixed F a) :
    Fixed η (graph h r m j n V a) := by
  intro g L ht hp
  rw [← mixed_column ht hp V hf a,← ha g]
  simp only [Mark.fill_apply,Mark.column,Frame.lowWord,map_sum,map_smul,
    Algebra.algebraMap_self,RingHom.id_apply,Acceleration.Menu.graph,fold_apply]
  exact Finset.sum_congr rfl fun i _ => congrArg (a i • ·) (Finset.sum_congr rfl fun z _ =>
    congrArg (_ • ·) (mixed_turn ht hp hs h g (hf z) (hr m j z)).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn
end
